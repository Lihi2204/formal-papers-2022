module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nana Dikhaminjia, Jemal Rogava, Mikheil
   Tsiklauri, "Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic
   Equation", arXiv:2202.12381, https://arxiv.org/abs/2202.12381, DOI:
   https://doi.org/10.1515/gmj-2022-2176. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.DampedResolvent
public import PaperLib.Analysis.UnboundedOperator.PositiveSqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_12381.Chebyshev

import PaperLib.Analysis.UnboundedOperator.Friedrichs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Problem Statement, Parallel Decomposition Scheme, and Error Identities

This module sets up the abstract Cauchy problem `(2.1)`–`(2.2)`, the operator splitting `(A.1)`,
the parallel type decomposition scheme `(E1.1)`–`(E1.2)`, the resolvent operators `L`, `S_j`, `S`,
`B`, `R_k`, the paper constants `ν, c, γ₀, γ₁, a_j, c₀..c₇`, the error functionals `Θ_k(τ)` and
`Θ̃_k(τ)`, and the exact Chebyshev error representation `(E1.11)`–`(E1.25)` for
*Parallel Type Decomposition Scheme for Quasi-Linear Abstract Hyperbolic Equation*
(`arXiv:2202.12381v1`) by N. Dikhaminjia, J. Rogava, and M. Tsiklauri.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2202_12381

/-! ### 1. Time Grid and Operator Evaluation Helpers -/

/-- Uniform time step `τ = T / n`. -/
noncomputable def tau (T : ℝ) (n : ℕ) : ℝ := T / n

theorem tau_def (T : ℝ) (n : ℕ) : tau T n = T / n := by rfl

theorem tau_pos {T : ℝ} {n : ℕ} (hT : 0 < T) (hn : 0 < n) : 0 < tau T n :=
  div_pos hT (Nat.cast_pos.mpr hn)

/-- Grid point `t_k = k * τ`. -/
noncomputable def gridPt (T : ℝ) (n k : ℕ) : ℝ := (k : ℝ) * tau T n

theorem gridPt_def (T : ℝ) (n k : ℕ) : gridPt T n k = (k : ℝ) * tau T n := by rfl

@[simp]
theorem gridPt_zero (T : ℝ) (n : ℕ) : gridPt T n 0 = 0 := by
  simp [gridPt_def]

@[simp]
theorem gridPt_succ_sub (T : ℝ) (n k : ℕ) :
    gridPt T n (k + 1) - gridPt T n k = tau T n := by
  simp only [gridPt_def, Nat.cast_succ]
  ring

theorem gridPt_sub_pred (T : ℝ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    gridPt T n k - gridPt T n (k - 1) = tau T n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp

theorem gridPt_mono (T : ℝ) (n : ℕ) {T_pos : 0 ≤ T} {j k : ℕ} (hjk : j ≤ k) :
    gridPt T n j ≤ gridPt T n k := by
  rw [gridPt_def, gridPt_def]
  have hτ : 0 ≤ tau T n := div_nonneg T_pos (Nat.cast_nonneg n)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) hτ

theorem gridPt_mem_Icc {T : ℝ} {n k : ℕ} (hT : 0 < T) (hn : 0 < n) (hk : k ≤ n) :
    gridPt T n k ∈ Set.Icc 0 T := by
  rw [gridPt_def, tau_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ (k : ℝ) * (T / n) := by positivity
  have hle : (k : ℝ) * (T / n) ≤ T := by
    calc (k : ℝ) * (T / n) ≤ (n : ℝ) * (T / n) := by gcongr
      _ = T := mul_div_cancel₀ T hn_pos.ne'
  exact ⟨h0, hle⟩

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Totalized evaluation of a partial linear operator `A` on `H`, equal to `A ⟨x, h⟩` on
`A.domain` and `0` outside. -/
noncomputable def opApplyOrZero (A : H →ₗ.[ℝ] H) (x : H) : H :=
  @dite H (x ∈ A.domain) (Classical.propDecidable _) (fun h ↦ A ⟨x, h⟩) (fun _ ↦ 0)

theorem opApplyOrZero_def (A : H →ₗ.[ℝ] H) (x : H) :
    opApplyOrZero A x =
      @dite H (x ∈ A.domain) (Classical.propDecidable _) (fun h ↦ A ⟨x, h⟩) (fun _ ↦ 0) := by
  rfl

@[simp]
theorem opApplyOrZero_of_mem {A : H →ₗ.[ℝ] H} {x : H} (hx : x ∈ A.domain) :
    opApplyOrZero A x = A ⟨x, hx⟩ := by
  rw [opApplyOrZero_def, dite_eq_left hx]

theorem opApplyOrZero_zero (A : H →ₗ.[ℝ] H) : opApplyOrZero A 0 = 0 := by
  rw [opApplyOrZero_of_mem A.domain.zero_mem]
  exact A.map_zero

theorem opApplyOrZero_sub {A : H →ₗ.[ℝ] H} {x y : H} (hx : x ∈ A.domain) (hy : y ∈ A.domain) :
    opApplyOrZero A (x - y) = opApplyOrZero A x - opApplyOrZero A y := by
  rw [opApplyOrZero_of_mem (A.domain.sub_mem hx hy), opApplyOrZero_of_mem hx,
    opApplyOrZero_of_mem hy]
  exact A.map_sub ⟨x, hx⟩ ⟨y, hy⟩

variable [CompleteSpace H]

/-- Totalized evaluation of `A^{1/2} := LinearPMap.posDefSqrt A`, equal to `A^{1/2} ⟨x, h⟩` on
`(posDefSqrt A).domain` and `0` outside. -/
noncomputable def sqrtApplyOrZero (A : H →ₗ.[ℝ] H) (x : H) : H :=
  @dite H (x ∈ (LinearPMap.posDefSqrt A).domain) (Classical.propDecidable _)
    (fun h ↦ LinearPMap.posDefSqrt A ⟨x, h⟩) (fun _ ↦ 0)

theorem sqrtApplyOrZero_def (A : H →ₗ.[ℝ] H) (x : H) :
    sqrtApplyOrZero A x =
      @dite H (x ∈ (LinearPMap.posDefSqrt A).domain) (Classical.propDecidable _)
        (fun h ↦ LinearPMap.posDefSqrt A ⟨x, h⟩) (fun _ ↦ 0) := by rfl

theorem sqrtApplyOrZero_of_mem {A : H →ₗ.[ℝ] H} {x : H}
    (hx : x ∈ (LinearPMap.posDefSqrt A).domain) :
    sqrtApplyOrZero A x = LinearPMap.posDefSqrt A ⟨x, hx⟩ := by
  rw [sqrtApplyOrZero_def, dite_eq_left hx]

theorem sqrtApplyOrZero_eq_posDefInvSqrt_apply {A : H →ₗ.[ℝ] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    {x : H} (hx : x ∈ A.domain) :
    sqrtApplyOrZero A x = LinearPMap.posDefInvSqrt A (opApplyOrZero A x) := by
  rw [sqrtApplyOrZero_of_mem (LinearPMap.domain_le_posDefSqrt_domain hA hA_lb hα hx),
    opApplyOrZero_of_mem hx, LinearPMap.posDefSqrt_of_mem_domain hA hA_lb hα ⟨x, hx⟩]

end Helpers

/-! ### 2. Elliptic Splitting, Scheme Weights, and Classical Solutions -/

section Weights

/-- Splitting weight condition: `∀ j, 0 < η j ∧ η j < 1` and `∑ j, η j = 1`. -/
def IsSchemeWeights {m : ℕ} (η : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, 0 < η j ∧ η j < 1) ∧ ∑ j : Fin m, η j = 1

theorem isSchemeWeights_iff {m : ℕ} {η : Fin m → ℝ} :
    IsSchemeWeights η ↔ (∀ j : Fin m, 0 < η j ∧ η j < 1) ∧ ∑ j : Fin m, η j = 1 := Iff.rfl

theorem IsSchemeWeights.eta_pos {m : ℕ} {η : Fin m → ℝ} (hη : IsSchemeWeights η) (j : Fin m) :
    0 < η j := (hη.1 j).1

theorem IsSchemeWeights.eta_lt_one {m : ℕ} {η : Fin m → ℝ} (hη : IsSchemeWeights η) (j : Fin m) :
    η j < 1 := (hη.1 j).2

theorem IsSchemeWeights.sum_eq_one {m : ℕ} {η : Fin m → ℝ} (hη : IsSchemeWeights η) :
    ∑ j : Fin m, η j = 1 := hη.2

theorem IsSchemeWeights.two_le {m : ℕ} {η : Fin m → ℝ} (hη : IsSchemeWeights η) : 2 ≤ m := by
  by_contra hlt
  have hle : m ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
  · have hsum := hη.sum_eq_one
    simp at hsum
  · have hsum := hη.sum_eq_one
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hsum
    linarith [hη.eta_lt_one 0]

end Weights

section OpLipschitz

variable {H : Type*} [NormedAddCommGroup H]

/-- Global Lipschitz condition on the nonlinear operator `M : H → H` with constant `0 < a`. -/
def IsOpLipschitz (M : H → H) (a : ℝ) : Prop :=
  0 < a ∧ ∀ u v : H, ‖M u - M v‖ ≤ a * ‖u - v‖

@[simp]
theorem isOpLipschitz_iff {M : H → H} {a : ℝ} :
    IsOpLipschitz M a ↔ 0 < a ∧ ∀ u v : H, ‖M u - M v‖ ≤ a * ‖u - v‖ := Iff.rfl

theorem IsOpLipschitz.a_pos {M : H → H} {a : ℝ} (hM : IsOpLipschitz M a) : 0 < a := hM.1

theorem IsOpLipschitz.norm_sub_le {M : H → H} {a : ℝ} (hM : IsOpLipschitz M a) (u v : H) :
    ‖M u - M v‖ ≤ a * ‖u - v‖ := hM.2 u v

theorem IsOpLipschitz.continuous {M : H → H} {a : ℝ} (hM : IsOpLipschitz M a) : Continuous M := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / a, div_pos hε hM.a_pos, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc ‖M y - M x‖ ≤ a * ‖y - x‖ := hM.norm_sub_le y x
    _ < a * (ε / a) := mul_lt_mul_of_pos_left hy hM.a_pos
    _ = ε := mul_div_cancel₀ ε hM.a_pos.ne'

end OpLipschitz

section EllipticSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Standing operator splitting assumption `(A.1)`: `0 < m`, `A` and each `Aj j` are self-adjoint
with strict positive lower bounds `α > 0` and `αj j > 0`, and `A = ∑ j : Fin m, Aj j`. -/
def IsEllipticSplitting {m : ℕ} (A : H →ₗ.[ℝ] H) (α : ℝ)
    (Aj : Fin m → H →ₗ.[ℝ] H) (αj : Fin m → ℝ) : Prop :=
  0 < m ∧ IsSelfAdjoint A ∧ A.HasLowerBound α ∧ 0 < α ∧
    (∀ j : Fin m, IsSelfAdjoint (Aj j) ∧ (Aj j).HasLowerBound (αj j) ∧ 0 < αj j) ∧
    A = ∑ j : Fin m, Aj j

theorem isEllipticSplitting_iff {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ} :
    IsEllipticSplitting A α Aj αj ↔
      0 < m ∧ IsSelfAdjoint A ∧ A.HasLowerBound α ∧ 0 < α ∧
        (∀ j : Fin m, IsSelfAdjoint (Aj j) ∧ (Aj j).HasLowerBound (αj j) ∧ 0 < αj j) ∧
        A = ∑ j : Fin m, Aj j := Iff.rfl

theorem IsEllipticSplitting.hm_pos {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) : 0 < m := hs.1

theorem IsEllipticSplitting.isSelfAdjoint_A {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) : IsSelfAdjoint A := hs.2.1

theorem IsEllipticSplitting.hasLowerBound_A {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) : A.HasLowerBound α := hs.2.2.1

theorem IsEllipticSplitting.alpha_pos {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) : 0 < α := hs.2.2.2.1

theorem IsEllipticSplitting.isSelfAdjoint_Aj {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (j : Fin m) : IsSelfAdjoint (Aj j) :=
  (hs.2.2.2.2.1 j).1

theorem IsEllipticSplitting.hasLowerBound_Aj {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (j : Fin m) : (Aj j).HasLowerBound (αj j) :=
  (hs.2.2.2.2.1 j).2.1

theorem IsEllipticSplitting.alphaj_pos {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (j : Fin m) : 0 < αj j :=
  (hs.2.2.2.2.1 j).2.2

theorem IsEllipticSplitting.split_eq {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) : A = ∑ j : Fin m, Aj j :=
  hs.2.2.2.2.2

theorem IsEllipticSplitting.domain_le {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (j : Fin m) : A.domain ≤ (Aj j).domain := by
  intro x hx
  have hsum : x ∈ (∑ k : Fin m, Aj k).domain := hs.split_eq ▸ hx
  exact (LinearPMap.mem_finset_sum_domain_iff Finset.univ Aj x).mp hsum j (Finset.mem_univ j)

theorem IsEllipticSplitting.apply_eq_sum {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (u : A.domain) :
    A u = ∑ j : Fin m, Aj j ⟨(u : H), hs.domain_le j u.2⟩ := by
  have hmem : (u : H) ∈ (∑ j : Fin m, Aj j).domain := hs.split_eq ▸ u.2
  have hcongr : A u = (∑ j : Fin m, Aj j) ⟨(u : H), hmem⟩ := by
    have hs_eq := hs.split_eq
    subst hs_eq
    rfl
  rw [hcongr, LinearPMap.finset_sum_apply]
  rw [← Finset.sum_attach (Finset.univ : Finset (Fin m))
    (fun j ↦ Aj j ⟨(u : H), hs.domain_le j u.2⟩)]

end EllipticSplitting

section StandingDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]


/-- Classical solution of the abstract hyperbolic Cauchy problem `(2.1)`–`(2.2)` on `[0, T]`:
`(a)` `u` is twice continuously differentiable on `[0, T]`; `(b)` `u(t) ∈ D(A)` for all
`t ∈ [0, T]` with `A u(t)` and `M(u(t))` continuous on `[0, T]`; `(c)` `u'' + A u + M(u) = f`
on `[0, T]` and `u(0) = φ₀`, `u'(0) = φ₁`. -/
def IsClassicalHyperbolicSolution (A : H →ₗ.[ℝ] H) (M : H → H) (f : ℝ → H)
    (φ₀ φ₁ : H) (T : ℝ) (u : ℝ → H) : Prop :=
  ∃ u' u'' Au : ℝ → H,
    ContinuousOn u' (Set.Icc 0 T) ∧
    ContinuousOn u'' (Set.Icc 0 T) ∧
    ContinuousOn Au (Set.Icc 0 T) ∧
    ContinuousOn (fun t ↦ M (u t)) (Set.Icc 0 T) ∧
    u 0 = φ₀ ∧ u' 0 = φ₁ ∧
    ∀ t ∈ Set.Icc 0 T,
      ∃ hut : u t ∈ A.domain,
        HasDerivWithinAt u (u' t) (Set.Icc 0 T) t ∧
        HasDerivWithinAt u' (u'' t) (Set.Icc 0 T) t ∧
        A ⟨u t, hut⟩ = Au t ∧
        u'' t + Au t + M (u t) = f t

theorem isClassicalHyperbolicSolution_iff {A : H →ₗ.[ℝ] H} {M : H → H} {f : ℝ → H}
    {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H} :
    IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u ↔
      ∃ u' u'' Au : ℝ → H,
        ContinuousOn u' (Set.Icc 0 T) ∧
        ContinuousOn u'' (Set.Icc 0 T) ∧
        ContinuousOn Au (Set.Icc 0 T) ∧
        ContinuousOn (fun t ↦ M (u t)) (Set.Icc 0 T) ∧
        u 0 = φ₀ ∧ u' 0 = φ₁ ∧
        ∀ t ∈ Set.Icc 0 T,
          ∃ hut : u t ∈ A.domain,
            HasDerivWithinAt u (u' t) (Set.Icc 0 T) t ∧
            HasDerivWithinAt u' (u'' t) (Set.Icc 0 T) t ∧
            A ⟨u t, hut⟩ = Au t ∧
            u'' t + Au t + M (u t) = f t := Iff.rfl

/-- Canonical first derivative of `u` within `[0, T]`. -/
noncomputable def solDeriv (T : ℝ) (u : ℝ → H) : ℝ → H :=
  derivWithin u (Set.Icc 0 T)

/-- Canonical second derivative of `u` within `[0, T]`. -/
noncomputable def solSecondDeriv (T : ℝ) (u : ℝ → H) : ℝ → H :=
  derivWithin (solDeriv T u) (Set.Icc 0 T)

/-- Totalized evaluation of `A` along `u`. -/
noncomputable def solApplyA (A : H →ₗ.[ℝ] H) (u : ℝ → H) (t : ℝ) : H :=
  opApplyOrZero A (u t)

/-- Totalized evaluation of `A^{1/2}` along `u`. -/
noncomputable def solApplySqrtA [CompleteSpace H] (A : H →ₗ.[ℝ] H) (u : ℝ → H) (t : ℝ) : H :=
  sqrtApplyOrZero A (u t)

theorem solDeriv_def (T : ℝ) (u : ℝ → H) :
    solDeriv T u = derivWithin u (Set.Icc 0 T) := by rfl

theorem solSecondDeriv_def (T : ℝ) (u : ℝ → H) :
    solSecondDeriv T u = derivWithin (solDeriv T u) (Set.Icc 0 T) := by rfl

theorem solApplyA_def (A : H →ₗ.[ℝ] H) (u : ℝ → H) (t : ℝ) :
    solApplyA A u t = opApplyOrZero A (u t) := by rfl

theorem solApplySqrtA_def [CompleteSpace H] (A : H →ₗ.[ℝ] H) (u : ℝ → H) (t : ℝ) :
    solApplySqrtA A u t = sqrtApplyOrZero A (u t) := by rfl

theorem IsClassicalHyperbolicSolution.mem_domain {A : H →ₗ.[ℝ] H} {M : H → H} {f : ℝ → H}
    {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : u t ∈ A.domain :=
  (hu.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2 t ht).choose

theorem IsClassicalHyperbolicSolution.apply_zero {A : H →ₗ.[ℝ] H} {M : H → H} {f : ℝ → H}
    {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) :
    u 0 = φ₀ :=
  hu.choose_spec.choose_spec.choose_spec.2.2.2.2.1

theorem IsClassicalHyperbolicSolution.hasDerivWithinAt_solDeriv {A : H →ₗ.[ℝ] H} {M : H → H}
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H} (hT : 0 < T)
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt u (solDeriv T u t) (Set.Icc 0 T) t := by
  rcases hu with ⟨u', u'', Au, _, _, _, _, _, _, hpt⟩
  obtain ⟨_, hd, _, _, _⟩ := hpt t ht
  have heq : solDeriv T u t = u' t :=
    hd.derivWithin ((uniqueDiffOn_Icc hT) t ht)
  rwa [heq]

theorem IsClassicalHyperbolicSolution.solDeriv_zero {A : H →ₗ.[ℝ] H} {M : H → H}
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H} (hT : 0 < T)
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) :
    solDeriv T u 0 = φ₁ := by
  rcases hu with ⟨u', u'', Au, _, _, _, _, _, h0', hpt⟩
  obtain ⟨_, hd, _, _, _⟩ := hpt 0 (Set.left_mem_Icc.mpr hT.le)
  have heq : solDeriv T u 0 = u' 0 :=
    hd.derivWithin ((uniqueDiffOn_Icc hT) 0 (Set.left_mem_Icc.mpr hT.le))
  rw [heq, h0']

theorem IsClassicalHyperbolicSolution.hasDerivWithinAt_solSecondDeriv {A : H →ₗ.[ℝ] H} {M : H → H}
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H} (hT : 0 < T)
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (solDeriv T u) (solSecondDeriv T u t) (Set.Icc 0 T) t := by
  rcases hu with ⟨u', u'', Au, _, _, _, _, _, _, hpt⟩
  have heqOn : Set.EqOn (solDeriv T u) u' (Set.Icc 0 T) := fun s hs ↦
    (hpt s hs).choose_spec.1.derivWithin ((uniqueDiffOn_Icc hT) s hs)
  have hd_u' : HasDerivWithinAt (solDeriv T u) (u'' t) (Set.Icc 0 T) t :=
    (hpt t ht).choose_spec.2.1.congr (fun s hs ↦ heqOn hs) (heqOn ht)
  have heq2 : solSecondDeriv T u t = u'' t :=
    hd_u'.derivWithin ((uniqueDiffOn_Icc hT) t ht)
  rwa [heq2]

theorem IsClassicalHyperbolicSolution.continuousOn_u {A : H →ₗ.[ℝ] H} {M : H → H} {f : ℝ → H}
    {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H} (hT : 0 < T)
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) : ContinuousOn u (Set.Icc 0 T) :=
  fun _ ht ↦ (hu.hasDerivWithinAt_solDeriv hT ht).continuousWithinAt

theorem IsClassicalHyperbolicSolution.continuousOn_solDeriv {A : H →ₗ.[ℝ] H} {M : H → H}
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H} (hT : 0 < T)
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) :
    ContinuousOn (solDeriv T u) (Set.Icc 0 T) := by
  rcases hu with ⟨u', u'', Au, hu', _, _, _, _, _, hpt⟩
  refine hu'.congr fun t ht ↦ ?_
  exact (hpt t ht).choose_spec.1.derivWithin ((uniqueDiffOn_Icc hT) t ht)

theorem IsClassicalHyperbolicSolution.continuousOn_solSecondDeriv {A : H →ₗ.[ℝ] H} {M : H → H}
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H} (hT : 0 < T)
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) :
    ContinuousOn (solSecondDeriv T u) (Set.Icc 0 T) := by
  rcases hu with ⟨u', u'', Au, _, hu'', _, _, _, _, hpt⟩
  have heqOn : Set.EqOn (solDeriv T u) u' (Set.Icc 0 T) := fun s hs ↦
    (hpt s hs).choose_spec.1.derivWithin ((uniqueDiffOn_Icc hT) s hs)
  refine hu''.congr fun t ht ↦ ?_
  have hd_u' : HasDerivWithinAt (solDeriv T u) (u'' t) (Set.Icc 0 T) t :=
    (hpt t ht).choose_spec.2.1.congr (fun s hs ↦ heqOn hs) (heqOn ht)
  exact hd_u'.derivWithin ((uniqueDiffOn_Icc hT) t ht)

theorem IsClassicalHyperbolicSolution.continuousOn_solApplyA {A : H →ₗ.[ℝ] H} {M : H → H}
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H}
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) :
    ContinuousOn (solApplyA A u) (Set.Icc 0 T) := by
  rcases hu with ⟨u', u'', Au, _, _, hAu, _, _, _, hpt⟩
  refine hAu.congr fun t ht ↦ ?_
  obtain ⟨hut, _, _, heq, _⟩ := hpt t ht
  rw [solApplyA_def, opApplyOrZero_of_mem hut, heq]

theorem IsClassicalHyperbolicSolution.continuousOn_comp_M {A : H →ₗ.[ℝ] H} {M : H → H}
    {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H}
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) :
    ContinuousOn (fun t ↦ M (u t)) (Set.Icc 0 T) :=
  hu.choose_spec.choose_spec.choose_spec.2.2.2.1

theorem IsClassicalHyperbolicSolution.pde_eq {A : H →ₗ.[ℝ] H} {M : H → H} {f : ℝ → H}
    {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H} (hT : 0 < T)
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    solSecondDeriv T u t + solApplyA A u t + M (u t) = f t := by
  rcases hu with ⟨u', u'', Au, _, _, _, _, _, _, hpt⟩
  have heqOn : Set.EqOn (solDeriv T u) u' (Set.Icc 0 T) := fun s hs ↦
    (hpt s hs).choose_spec.1.derivWithin ((uniqueDiffOn_Icc hT) s hs)
  obtain ⟨hut, _, hd2, hAu_eq, hpde⟩ := hpt t ht
  have hd_u' : HasDerivWithinAt (solDeriv T u) (u'' t) (Set.Icc 0 T) t :=
    hd2.congr (fun s hs ↦ heqOn hs) (heqOn ht)
  have heq2 : solSecondDeriv T u t = u'' t :=
    hd_u'.derivWithin ((uniqueDiffOn_Icc hT) t ht)
  rw [heq2, solApplyA_def, opApplyOrZero_of_mem hut, hAu_eq, hpde]

theorem IsClassicalHyperbolicSolution.continuousOn_solApplySqrtA [CompleteSpace H]
    {A : H →ₗ.[ℝ] H} {α : ℝ} (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} {u : ℝ → H}
    (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u) :
    ContinuousOn (solApplySqrtA A u) (Set.Icc 0 T) := by
  have hcont : ContinuousOn (fun t ↦ LinearPMap.posDefInvSqrt A (solApplyA A u t)) (Set.Icc 0 T) :=
    (LinearPMap.posDefInvSqrt A).continuous.comp_continuousOn hu.continuousOn_solApplyA
  refine hcont.congr fun t ht ↦ ?_
  dsimp only
  rw [solApplySqrtA_def, solApplyA_def]
  exact sqrtApplyOrZero_eq_posDefInvSqrt_apply hA hA_lb hα (hu.mem_domain ht)

end StandingDefinitions

/-! ### 3. Resolvent Operators, Scheme Definition, and Constants -/

section ResolventsAndScheme

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Bounded resolvent `L = (I + τ² A)⁻¹`. -/
noncomputable def schemeL (A : H →ₗ.[ℝ] H) (τ : ℝ) : H →L[ℝ] H :=
  LinearPMap.dampedInv A (τ ^ 2)

/-- Split bounded resolvent `S_j = (I + τ² η_j⁻¹ A_j)⁻¹`. -/
noncomputable def schemeSj {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (τ : ℝ) (j : Fin m) : H →L[ℝ] H :=
  LinearPMap.dampedInv (Aj j) (τ ^ 2 * (η j)⁻¹)

/-- Weighted average operator `S = ∑ j, η_j S_j`. -/
noncomputable def schemeS {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (τ : ℝ) : H →L[ℝ] H :=
  ∑ j : Fin m, (η j) • schemeSj Aj η τ j

/-- Nonnegative square root `B = S^{1/2}`. -/
noncomputable def schemeB {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (τ : ℝ) : H →L[ℝ] H :=
  CFC.sqrt (schemeS Aj η τ)

/-- Chebyshev propagator operator `R_k = B^k U_k(B)` (`R_k = 0` for `k < 0`). -/
noncomputable def schemeRk {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (τ : ℝ) (k : ℤ) : H →L[ℝ] H :=
  chebyshevPropOp (schemeB Aj η τ) k

omit [CompleteSpace H] in
theorem schemeL_def (A : H →ₗ.[ℝ] H) (τ : ℝ) :
    schemeL A τ = LinearPMap.dampedInv A (τ ^ 2) := by rfl

omit [CompleteSpace H] in
theorem schemeSj_def {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ) (τ : ℝ) (j : Fin m) :
    schemeSj Aj η τ j = LinearPMap.dampedInv (Aj j) (τ ^ 2 * (η j)⁻¹) := by rfl

omit [CompleteSpace H] in
theorem schemeS_def {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ) (τ : ℝ) :
    schemeS Aj η τ = ∑ j : Fin m, (η j) • schemeSj Aj η τ j := by rfl

theorem schemeB_def {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ) (τ : ℝ) :
    schemeB Aj η τ = CFC.sqrt (schemeS Aj η τ) := by rfl

theorem schemeRk_def {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ) (τ : ℝ) (k : ℤ) :
    schemeRk Aj η τ k = chebyshevPropOp (schemeB Aj η τ) k := by rfl

omit [CompleteSpace H] in
@[simp]
theorem schemeS_apply {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ) (τ : ℝ) (x : H) :
    schemeS Aj η τ x = ∑ j : Fin m, (η j) • schemeSj Aj η τ j x := by
  rw [schemeS_def, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

theorem schemeL_mem_domain {A : H →ₗ.[ℝ] H} {α τ : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hτ : τ ≠ 0) (x : H) :
    schemeL A τ x ∈ A.domain := by
  rw [schemeL_def]
  exact LinearPMap.dampedInv_mem_domain hA hA_lb hα (sq_pos_of_ne_zero hτ) x

theorem apply_schemeL_add {A : H →ₗ.[ℝ] H} {α τ : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hτ : τ ≠ 0) (x : H) :
    schemeL A τ x + (τ ^ 2) • A ⟨schemeL A τ x, schemeL_mem_domain hA hA_lb hα hτ x⟩ = x := by
  simpa [schemeL_def] using
    LinearPMap.apply_dampedInv_add hA hA_lb hα (sq_pos_of_ne_zero hτ) x

theorem schemeL_apply_add {A : H →ₗ.[ℝ] H} {α τ : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (hτ : τ ≠ 0)
    (u : A.domain) :
    schemeL A τ ((u : H) + (τ ^ 2) • A u) = (u : H) := by
  simpa [schemeL_def] using
    LinearPMap.dampedInv_apply_add hA hA_lb hα (sq_pos_of_ne_zero hτ) u

theorem isSelfAdjoint_schemeL {A : H →ₗ.[ℝ] H} {α : ℝ} (hA : IsSelfAdjoint A)
    (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (τ : ℝ) :
    IsSelfAdjoint (schemeL A τ) := by
  rw [schemeL_def]
  exact LinearPMap.isSelfAdjoint_dampedInv hA hA_lb hα (sq_nonneg τ)

theorem schemeL_nonneg {A : H →ₗ.[ℝ] H} {α : ℝ} (hA : IsSelfAdjoint A)
    (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (τ : ℝ) :
    0 ≤ schemeL A τ := by
  rw [schemeL_def]
  exact LinearPMap.dampedInv_nonneg hA hA_lb hα (sq_nonneg τ)

theorem norm_schemeL_le_one {A : H →ₗ.[ℝ] H} {α : ℝ} (hA : IsSelfAdjoint A)
    (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (τ : ℝ) :
    ‖schemeL A τ‖ ≤ 1 := by
  rw [schemeL_def]
  exact LinearPMap.norm_dampedInv_le_one hA hA_lb hα (sq_nonneg τ)

theorem schemeL_le_one {A : H →ₗ.[ℝ] H} {α : ℝ} (hA : IsSelfAdjoint A)
    (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α) (τ : ℝ) :
    schemeL A τ ≤ (1 : H →L[ℝ] H) := by
  rw [schemeL_def]
  exact LinearPMap.dampedInv_le_one hA hA_lb hα (sq_nonneg τ)

theorem schemeS_nonneg {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ} (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) :
    0 ≤ schemeS Aj η τ := by
  rw [schemeS_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hSj_nn := LinearPMap.dampedInv_nonneg (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j)
    (hs.alphaj_pos j).le (mul_nonneg (sq_nonneg τ) (inv_nonneg.mpr (hη.eta_pos j).le))
  have hη_nn : (0 : ℝ) ≤ η j := (hη.eta_pos j).le
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def]
  have hSj_pos := (ContinuousLinearMap.nonneg_iff_isPositive.mp hSj_nn |>
    ContinuousLinearMap.isPositive_def.mp)
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ?_, fun x ↦ ?_⟩
  · have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hSj_pos.1
    rw [← schemeSj_def] at hsa
    rw [isSelfAdjoint_iff, star_smul, star_trivial, hsa.star_eq]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, real_inner_smul_left]
    exact mul_nonneg hη_nn (hSj_pos.2 x)

theorem schemeB_sq {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ} (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (τ : ℝ) :
    schemeB Aj η τ ^ 2 = schemeS Aj η τ := by
  rw [schemeB_def, sq]
  exact CFC.sqrt_mul_sqrt_self (schemeS Aj η τ) (schemeS_nonneg hs hη τ)

/-- Local parallel subproblem solution `y_{j, k+1}` solving `(E1.1)`. -/
noncomputable def schemeLocalSol {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (T : ℝ) (n : ℕ) (v : ℕ → H) (k : ℕ) (j : Fin m) : H :=
  schemeSj Aj η (tau T n) j
    ((2 : ℝ) • v k - v (k - 1) +
      if j.1 = 0 then (tau T n ^ 2 * (η j)⁻¹) • (f (gridPt T n k) - M (v k)) else 0)

omit [CompleteSpace H] in
theorem schemeLocalSol_def {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (T : ℝ) (n : ℕ) (v : ℕ → H) (k : ℕ) (j : Fin m) :
    schemeLocalSol Aj η M f T n v k j =
      schemeSj Aj η (tau T n) j
        ((2 : ℝ) • v k - v (k - 1) +
          if j.1 = 0 then (tau T n ^ 2 * (η j)⁻¹) • (f (gridPt T n k) - M (v k)) else 0) := by
  rfl

/-- One step of the parallel decomposition scheme `v_{k+1} = ∑ j, η_j y_{j, k+1}`. -/
def IsParallelSchemeStep {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (T : ℝ) (n : ℕ) (v : ℕ → H) (k : ℕ) : Prop :=
  v (k + 1) = ∑ j : Fin m, (η j) • schemeLocalSol Aj η M f T n v k j

omit [CompleteSpace H] in
theorem isParallelSchemeStep_iff {m : ℕ} {Aj : Fin m → H →ₗ.[ℝ] H} {η : Fin m → ℝ}
    {M : H → H} {f : ℝ → H} {T : ℝ} {n : ℕ} {v : ℕ → H} {k : ℕ} :
    IsParallelSchemeStep Aj η M f T n v k ↔
      v (k + 1) = ∑ j : Fin m, (η j) • schemeLocalSol Aj η M f T n v k j := Iff.rfl

/-- Equivalence between `IsParallelSchemeStep` and the implicit parallel difference system
`(E1.1)` (`y_{j,k+1} ∈ D(A_j)`). -/
theorem isParallelSchemeStep_iff_differenceEq {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ} (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) (M : H → H) (f : ℝ → H)
    {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (v : ℕ → H) (k : ℕ) :
    IsParallelSchemeStep Aj η M f T n v k ↔
      ∃ y : Fin m → H,
        (∀ j : Fin m, ∃ hy : y j ∈ (Aj j).domain,
          (η j * (tau T n)⁻¹ ^ 2) • (y j - (2 : ℝ) • v k + v (k - 1)) + Aj j ⟨y j, hy⟩ =
            if j.1 = 0 then f (gridPt T n k) - M (v k) else 0) ∧
        v (k + 1) = ∑ j : Fin m, (η j) • y j := by
  have hτ : 0 < tau T n := tau_pos hT hn
  have hcj : ∀ j : Fin m, 0 < tau T n ^ 2 * (η j)⁻¹ := fun j ↦
    mul_pos (sq_pos_of_pos hτ) (inv_pos.mpr (hη.eta_pos j))
  constructor
  · intro hv
    refine ⟨schemeLocalSol Aj η M f T n v k, fun j ↦ ?_, hv⟩
    let rhs := (2 : ℝ) • v k - v (k - 1) +
      if j.1 = 0 then (tau T n ^ 2 * (η j)⁻¹) • (f (gridPt T n k) - M (v k)) else 0
    have hy_mem : schemeLocalSol Aj η M f T n v k j ∈ (Aj j).domain :=
      LinearPMap.dampedInv_mem_domain (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j)
        (hs.alphaj_pos j).le (hcj j) rhs
    refine ⟨hy_mem, ?_⟩
    have happ := LinearPMap.apply_dampedInv_add (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j)
      (hs.alphaj_pos j).le (hcj j) rhs
    change schemeLocalSol Aj η M f T n v k j +
        (tau T n ^ 2 * (η j)⁻¹) • Aj j ⟨schemeLocalSol Aj η M f T n v k j, hy_mem⟩ = rhs at happ
    have hmul := congrArg (fun z : H ↦ (η j * (tau T n)⁻¹ ^ 2) • z) happ
    have hcoeff : (η j * (tau T n)⁻¹ ^ 2) * (tau T n ^ 2 * (η j)⁻¹) = 1 := by
      have h1 : η j ≠ 0 := (hη.eta_pos j).ne'
      have h2 : tau T n ≠ 0 := hτ.ne'
      field_simp [h1, h2]
    rw [smul_add, smul_smul, hcoeff, one_smul] at hmul
    have hlhs : (η j * (tau T n)⁻¹ ^ 2) •
        (schemeLocalSol Aj η M f T n v k j - (2 : ℝ) • v k + v (k - 1)) +
        Aj j ⟨schemeLocalSol Aj η M f T n v k j, hy_mem⟩ =
        (η j * (tau T n)⁻¹ ^ 2) • rhs -
          (η j * (tau T n)⁻¹ ^ 2) • ((2 : ℝ) • v k - v (k - 1)) := by
      calc (η j * (tau T n)⁻¹ ^ 2) •
            (schemeLocalSol Aj η M f T n v k j - (2 : ℝ) • v k + v (k - 1)) +
            Aj j ⟨schemeLocalSol Aj η M f T n v k j, hy_mem⟩
          = ((η j * (tau T n)⁻¹ ^ 2) • schemeLocalSol Aj η M f T n v k j +
              Aj j ⟨schemeLocalSol Aj η M f T n v k j, hy_mem⟩) -
            (η j * (tau T n)⁻¹ ^ 2) • ((2 : ℝ) • v k - v (k - 1)) := by
              rw [show schemeLocalSol Aj η M f T n v k j - (2 : ℝ) • v k + v (k - 1) =
                schemeLocalSol Aj η M f T n v k j - ((2 : ℝ) • v k - v (k - 1)) by abel,
                smul_sub]
              abel
        _ = (η j * (tau T n)⁻¹ ^ 2) • rhs -
            (η j * (tau T n)⁻¹ ^ 2) • ((2 : ℝ) • v k - v (k - 1)) := by rw [hmul]
    rw [hlhs]
    dsimp only [rhs]
    rw [smul_add, add_sub_cancel_left]
    split_ifs
    · rw [smul_smul, hcoeff, one_smul]
    · simp
  · rintro ⟨y, hy_eq, hv⟩
    rw [isParallelSchemeStep_iff, hv]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    obtain ⟨hy, heq⟩ := hy_eq j
    have hcoeff : (tau T n ^ 2 * (η j)⁻¹) * (η j * (tau T n)⁻¹ ^ 2) = 1 := by
      have h1 : η j ≠ 0 := (hη.eta_pos j).ne'
      have h2 : tau T n ≠ 0 := hτ.ne'
      field_simp [h1, h2]
    have hmul := congrArg (fun z : H ↦ (tau T n ^ 2 * (η j)⁻¹) • z) heq
    rw [smul_add, smul_smul, hcoeff, one_smul] at hmul
    have hleft := LinearPMap.dampedInv_apply_add (hs.isSelfAdjoint_Aj j) (hs.hasLowerBound_Aj j)
      (hs.alphaj_pos j).le (hcj j) ⟨y j, hy⟩
    have hadd : y j + (tau T n ^ 2 * (η j)⁻¹) • Aj j ⟨y j, hy⟩ =
        (2 : ℝ) • v k - v (k - 1) +
          if j.1 = 0 then (tau T n ^ 2 * (η j)⁻¹) • (f (gridPt T n k) - M (v k)) else 0 := by
      calc y j + (tau T n ^ 2 * (η j)⁻¹) • Aj j ⟨y j, hy⟩
          = (2 : ℝ) • v k - v (k - 1) +
              ((y j - (2 : ℝ) • v k + v (k - 1)) +
                (tau T n ^ 2 * (η j)⁻¹) • Aj j ⟨y j, hy⟩) := by abel
        _ = (2 : ℝ) • v k - v (k - 1) +
              (tau T n ^ 2 * (η j)⁻¹) •
                (if j.1 = 0 then f (gridPt T n k) - M (v k) else 0) := by rw [hmul]
        _ = _ := by
              split_ifs <;> simp
    rw [schemeLocalSol_def, schemeSj_def, ← hadd]
    exact hleft.symm

/-- Scheme recurrence `(E1.1)` across all interior indices `1 ≤ k < n`. -/
def IsParallelSchemeRec {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (T : ℝ) (n : ℕ) (v : ℕ → H) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k < n → IsParallelSchemeStep Aj η M f T n v k

omit [CompleteSpace H] in
theorem isParallelSchemeRec_iff {m : ℕ} {Aj : Fin m → H →ₗ.[ℝ] H} {η : Fin m → ℝ}
    {M : H → H} {f : ℝ → H} {T : ℝ} {n : ℕ} {v : ℕ → H} :
    IsParallelSchemeRec Aj η M f T n v ↔
      ∀ k : ℕ, 1 ≤ k → k < n → IsParallelSchemeStep Aj η M f T n v k := Iff.rfl

/-- Scheme initialization `(E1.2)`: `v₀ = φ₀`, `v₁ = φ₀ + τ φ₁`. -/
def IsParallelSchemeInit (φ₀ φ₁ : H) (T : ℝ) (n : ℕ) (v : ℕ → H) : Prop :=
  v 0 = φ₀ ∧ v 1 = φ₀ + tau T n • φ₁

omit [CompleteSpace H] in
theorem isParallelSchemeInit_iff {φ₀ φ₁ : H} {T : ℝ} {n : ℕ} {v : ℕ → H} :
    IsParallelSchemeInit φ₀ φ₁ T n v ↔ v 0 = φ₀ ∧ v 1 = φ₀ + tau T n • φ₁ := Iff.rfl

/-- Full parallel decomposition scheme `(E1.1)`–`(E1.2)`. -/
def IsParallelScheme {m : ℕ} (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (φ₀ φ₁ : H) (T : ℝ) (n : ℕ) (v : ℕ → H) : Prop :=
  IsParallelSchemeInit φ₀ φ₁ T n v ∧ IsParallelSchemeRec Aj η M f T n v

omit [CompleteSpace H] in
theorem isParallelScheme_iff {m : ℕ} {Aj : Fin m → H →ₗ.[ℝ] H} {η : Fin m → ℝ}
    {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} {n : ℕ} {v : ℕ → H} :
    IsParallelScheme Aj η M f φ₀ φ₁ T n v ↔
      IsParallelSchemeInit φ₀ φ₁ T n v ∧ IsParallelSchemeRec Aj η M f T n v := Iff.rfl

/-- Source term `ψ_k = S_1 (f(t_k) - M(v_k))` in `(E1.9)`. -/
noncomputable def schemePsi {m : ℕ} (hm : 0 < m) (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (T : ℝ) (n : ℕ) (v : ℕ → H) (k : ℕ) : H :=
  schemeSj Aj η (tau T n) ⟨0, hm⟩ (f (gridPt T n k) - M (v k))

omit [CompleteSpace H] in
theorem schemePsi_def {m : ℕ} (hm : 0 < m) (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ)
    (M : H → H) (f : ℝ → H) (T : ℝ) (n : ℕ) (v : ℕ → H) (k : ℕ) :
    schemePsi hm Aj η M f T n v k =
      schemeSj Aj η (tau T n) ⟨0, hm⟩ (f (gridPt T n k) - M (v k)) := by rfl

/-- Averaged difference equation `(E1.9)`: `v_{k+1} - 2 S v_k + S v_{k-1} = τ² ψ_k`. -/
theorem parallelScheme_eq {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ} (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {M : H → H} {f : ℝ → H} {T : ℝ} {n : ℕ}
    {v : ℕ → H} {k : ℕ} (hv : IsParallelSchemeStep Aj η M f T n v k) :
    v (k + 1) - (2 : ℝ) • schemeS Aj η (tau T n) (v k) +
        schemeS Aj η (tau T n) (v (k - 1)) =
      (tau T n ^ 2) • schemePsi hs.hm_pos Aj η M f T n v k := by
  rw [isParallelSchemeStep_iff] at hv
  rw [hv, schemeS_apply, schemeS_apply, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin m,
      η j • schemeLocalSol Aj η M f T n v k j -
        (2 : ℝ) • (η j • schemeSj Aj η (tau T n) j (v k)) +
        η j • schemeSj Aj η (tau T n) j (v (k - 1)) =
        if j = ⟨0, hs.hm_pos⟩ then
          (tau T n ^ 2) • schemePsi hs.hm_pos Aj η M f T n v k
        else 0 := by
    intro j
    by_cases hj : j = ⟨0, hs.hm_pos⟩
    · subst hj
      have h0_eq : ((⟨0, hs.hm_pos⟩ : Fin m).1 = 0) := rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), schemeLocalSol_def,
        ite_eq_left_of_eq_true _ _ (eq_true h0_eq), map_add, map_sub, map_smul, map_smul]
      rw [smul_add, smul_sub, smul_smul, smul_smul]
      have hrec : schemeSj Aj η (tau T n) ⟨0, hs.hm_pos⟩ (f (gridPt T n k) - M (v k)) =
          schemePsi hs.hm_pos Aj η M f T n v k := rfl
      rw [hrec]
      have hη0 : η ⟨0, hs.hm_pos⟩ ≠ 0 := (hη.eta_pos _).ne'
      have hcancel : η ⟨0, hs.hm_pos⟩ * (tau T n ^ 2 * (η ⟨0, hs.hm_pos⟩)⁻¹) = tau T n ^ 2 := by
        field_simp [hη0]
      rw [hcancel, mul_comm (η ⟨0, hs.hm_pos⟩) 2, ← smul_smul]
      simp only [two_smul]
      abel
    · have hj_ne : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hj), schemeLocalSol_def,
        ite_eq_right_of_eq_false _ _ (eq_false hj_ne), add_zero, map_sub, map_smul]
      simp only [two_smul, smul_sub, smul_add]
      abel
  refine (Finset.sum_congr rfl fun j _ ↦ hterm j).trans ?_
  simp

end ResolventsAndScheme

/-! ### 4. Paper Constants and Error Functionals -/

section Constants

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Minimum coercivity constant `ν = min_j α_j`. -/
noncomputable def schemeNu {m : ℕ} (hm : 0 < m) (αj : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) αj

theorem schemeNu_def {m : ℕ} (hm : 0 < m) (αj : Fin m → ℝ) :
    schemeNu hm αj =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) αj := by rfl

theorem schemeNu_pos {m : ℕ} (hm : 0 < m) {αj : Fin m → ℝ} (hαj : ∀ j, 0 < αj j) :
    0 < schemeNu hm αj := by
  rw [schemeNu_def, Finset.lt_inf'_iff]
  exact fun j _ ↦ hαj j

theorem schemeNu_le {m : ℕ} (hm : 0 < m) (αj : Fin m → ℝ) (j : Fin m) :
    schemeNu hm αj ≤ αj j :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- Exponential growth constant `c = ν^{-1/2} a`. -/
noncomputable def schemeExpConst {m : ℕ} (hm : 0 < m) (αj : Fin m → ℝ) (a : ℝ) : ℝ :=
  (Real.sqrt (schemeNu hm αj))⁻¹ * a

theorem schemeExpConst_def {m : ℕ} (hm : 0 < m) (αj : Fin m → ℝ) (a : ℝ) :
    schemeExpConst hm αj a = (Real.sqrt (schemeNu hm αj))⁻¹ * a := by rfl

/-- Initial derivative error constant `γ₀ = ν^{-1/2} + c τ²`. -/
noncomputable def schemeGamma0 {m : ℕ} (hm : 0 < m) (αj : Fin m → ℝ)
    (a T : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt (schemeNu hm αj))⁻¹ + schemeExpConst hm αj a * tau T n ^ 2

theorem schemeGamma0_def {m : ℕ} (hm : 0 < m) (αj : Fin m → ℝ) (a T : ℝ) (n : ℕ) :
    schemeGamma0 hm αj a T n =
      (Real.sqrt (schemeNu hm αj))⁻¹ + schemeExpConst hm αj a * tau T n ^ 2 := by rfl

/-- Initial value error constant `γ₁ = 1 + c τ`. -/
noncomputable def schemeGamma1 {m : ℕ} (hm : 0 < m) (αj : Fin m → ℝ)
    (a T : ℝ) (n : ℕ) : ℝ :=
  1 + schemeExpConst hm αj a * tau T n

theorem schemeGamma1_def {m : ℕ} (hm : 0 < m) (αj : Fin m → ℝ) (a T : ℝ) (n : ℕ) :
    schemeGamma1 hm αj a T n = 1 + schemeExpConst hm αj a * tau T n := by rfl

/-- Bounded operator `A_j A⁻¹ : H →L[ℝ] H`. -/
noncomputable def schemeAjOp {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (j : Fin m) : H →L[ℝ] H :=
  LinearPMap.compPosDefInv hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
    (hs.isSelfAdjoint_Aj j).isClosed (hs.domain_le j)

theorem schemeAjOp_def {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (j : Fin m) :
    schemeAjOp hs j = LinearPMap.compPosDefInv hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
      (hs.isSelfAdjoint_Aj j).isClosed (hs.domain_le j) := by rfl

theorem schemeAjOp_apply_self {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (j : Fin m) (u : A.domain) :
    schemeAjOp hs j (A u) = Aj j ⟨(u : H), hs.domain_le j u.2⟩ :=
  LinearPMap.compPosDefInv_apply_self hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos
    (hs.isSelfAdjoint_Aj j).isClosed (hs.domain_le j) u

/-- Operator norm `a_j = ‖A_j A⁻¹‖`. -/
noncomputable def schemeAjBound {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (j : Fin m) : ℝ :=
  ‖schemeAjOp hs j‖

theorem schemeAjBound_def {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (j : Fin m) :
    schemeAjBound hs j = ‖schemeAjOp hs j‖ := by rfl

theorem schemeAjBound_nonneg {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (j : Fin m) : 0 ≤ schemeAjBound hs j :=
  norm_nonneg _

/-- Paper constant `c₀ = ∑ j, η_j^{-1/2} a_j`. -/
noncomputable def schemeC0 {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (Real.sqrt (η j))⁻¹ * schemeAjBound hs j

theorem schemeC0_def {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) :
    schemeC0 hs η = ∑ j : Fin m, (Real.sqrt (η j))⁻¹ * schemeAjBound hs j := by rfl

/-- Paper constant `c₁ = ∑ j, η_j^{-3/2} (η_j^{-1} a_j + 1)`. -/
noncomputable def schemeC1 {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (Real.sqrt (η j))⁻¹ ^ 3 * ((η j)⁻¹ * schemeAjBound hs j + 1)

theorem schemeC1_def {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) :
    schemeC1 hs η =
      ∑ j : Fin m, (Real.sqrt (η j))⁻¹ ^ 3 * ((η j)⁻¹ * schemeAjBound hs j + 1) := by rfl

/-- Paper constant `c₂ = m + c₀`. -/
noncomputable def schemeC2 {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) : ℝ :=
  (m : ℝ) + schemeC0 hs η

theorem schemeC2_def {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) :
    schemeC2 hs η = (m : ℝ) + schemeC0 hs η := by rfl

/-- Paper constant `c₃ = η_1^{-1/2} + m + c₀`. -/
noncomputable def schemeC3 {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) : ℝ :=
  (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ + (m : ℝ) + schemeC0 hs η

theorem schemeC3_def {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) :
    schemeC3 hs η = (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ + (m : ℝ) + schemeC0 hs η := by rfl

/-- Paper constant `c₄ = ∑ j, η_j^{-1} (η_j^{-1} a_j + 1)`. -/
noncomputable def schemeC4 {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (η j)⁻¹ * ((η j)⁻¹ * schemeAjBound hs j + 1)

theorem schemeC4_def {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) :
    schemeC4 hs η = ∑ j : Fin m, (η j)⁻¹ * ((η j)⁻¹ * schemeAjBound hs j + 1) := by rfl

/-- Paper constant `c₅ = c₄ + c₁`. -/
noncomputable def schemeC5 {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) : ℝ :=
  schemeC4 hs η + schemeC1 hs η

theorem schemeC5_def {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) :
    schemeC5 hs η = schemeC4 hs η + schemeC1 hs η := by rfl

/-- Paper constant `c₆ = η_1^{-1/2} + m + c₀`. -/
noncomputable def schemeC6 {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) : ℝ :=
  (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ + (m : ℝ) + schemeC0 hs η

theorem schemeC6_def {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) :
    schemeC6 hs η = (Real.sqrt (η ⟨0, hs.hm_pos⟩))⁻¹ + (m : ℝ) + schemeC0 hs η := by rfl

/-- Paper constant `c₇ = c₄ + c₁ + c₆`. -/
noncomputable def schemeC7 {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) : ℝ :=
  schemeC4 hs η + schemeC1 hs η + schemeC6 hs η

theorem schemeC7_def {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ) :
    schemeC7 hs η = schemeC4 hs η + schemeC1 hs η + schemeC6 hs η := by rfl

/-- Modified forcing `f̃(t) = f(t) - M(u(t))`. -/
def schemeFTilde (M : H → H) (f u : ℝ → H) (t : ℝ) : H :=
  f t - M (u t)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem schemeFTilde_def (M : H → H) (f u : ℝ → H) (t : ℝ) :
    schemeFTilde M f u t = f t - M (u t) := by rfl

/-- Oscillation functional `J_i(t, g) = ‖g(t_i) - g(t)‖`. -/
noncomputable def schemeJ (T : ℝ) (n : ℕ) (g : ℝ → H) (i : ℕ) (t : ℝ) : ℝ :=
  ‖g (gridPt T n i) - g t‖

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem schemeJ_def (T : ℝ) (n : ℕ) (g : ℝ → H) (i : ℕ) (t : ℝ) :
    schemeJ T n g i t = ‖g (gridPt T n i) - g t‖ := by rfl

/-- Error functional `z_k = v_k - u(t_k)` for `u : ℝ → H`. -/
noncomputable def gridError (T : ℝ) (n : ℕ) (u : ℝ → H) (v : ℕ → H) (k : ℕ) : H :=
  v k - u (gridPt T n k)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
@[simp]
theorem gridError_def (T : ℝ) (n : ℕ) (u : ℝ → H) (v : ℕ → H) (k : ℕ) :
    gridError T n u v k = v k - u (gridPt T n k) := by rfl

/-- Consistency functional `Θ_k(τ)` in Theorem 3.1. -/
noncomputable def schemeTheta {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ)
    (M : H → H) (f u : ℝ → H) (T : ℝ) (n k : ℕ) : ℝ :=
  let τ := tau T n
  let c1 := schemeC1 hs η
  let c2 := schemeC2 hs η
  let c3 := schemeC3 hs η
  τ ^ 2 * ∑ i ∈ Finset.Icc 1 k,
    (c1 * ‖solApplyA A u (gridPt T n i)‖ + c3 * ‖schemeFTilde M f u (gridPt T n i)‖) +
  τ * ∑ i ∈ Finset.Icc 1 k,
    (c1 * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i - 1)) +
      c2 * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i + 1))) +
  c2 * ∑ i ∈ Finset.Icc 1 k,
    ∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
      (schemeJ T n (solApplySqrtA A u) i t +
        schemeJ T n (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t)

theorem schemeTheta_def {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ)
    (M : H → H) (f u : ℝ → H) (T : ℝ) (n k : ℕ) :
    schemeTheta hs η M f u T n k =
      let τ := tau T n
      let c1 := schemeC1 hs η
      let c2 := schemeC2 hs η
      let c3 := schemeC3 hs η
      τ ^ 2 * ∑ i ∈ Finset.Icc 1 k,
        (c1 * ‖solApplyA A u (gridPt T n i)‖ + c3 * ‖schemeFTilde M f u (gridPt T n i)‖) +
      τ * ∑ i ∈ Finset.Icc 1 k,
        (c1 * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i - 1)) +
          c2 * schemeJ T n (solApplySqrtA A u) i (gridPt T n (i + 1))) +
      c2 * ∑ i ∈ Finset.Icc 1 k,
        ∫ t in gridPt T n (i - 1)..gridPt T n (i + 1),
          (schemeJ T n (solApplySqrtA A u) i t +
            schemeJ T n (fun s ↦ LinearPMap.posDefInvSqrt A (schemeFTilde M f u s)) i t) := by
  rfl

/-- Consistency functional `Θ̃_k(τ)` in Theorem 6.1. -/
noncomputable def schemeThetaTilde {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ)
    (M : H → H) (a : ℝ) (f : ℝ → H) (φ₀ : H) (u : ℝ → H) (v : ℕ → H)
    (T : ℝ) (n k : ℕ) : ℝ :=
  let τ := tau T n
  let c1 := schemeC1 hs η
  let c5 := schemeC5 hs η
  let c6 := schemeC6 hs η
  let c7 := schemeC7 hs η
  τ * ∑ i ∈ Finset.Icc 1 k,
    (c5 * schemeJ T n (solSecondDeriv T u) i (gridPt T n (i - 1)) +
      schemeJ T n (solSecondDeriv T u) i (gridPt T n (i + 1)) +
      a * c6 * schemeJ T n u i (gridPt T n (i - 1))) +
  τ * ∑ i ∈ Finset.Icc 1 k,
    (c7 * schemeJ T n f i (gridPt T n (i - 1)) + schemeJ T n f i (gridPt T n (i - 1))) +
  ∑ i ∈ Finset.Icc 1 k,
    ((∫ t in gridPt T n (i - 1)..gridPt T n (i + 1), schemeJ T n (solSecondDeriv T u) i t) +
      τ * a * ‖gridError T n u v i‖) +
  τ * (c1 * ‖opApplyOrZero A φ₀‖ + c6 * (‖f 0‖ + ‖M φ₀‖))

theorem schemeThetaTilde_def {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ}
    (hs : IsEllipticSplitting A α Aj αj) (η : Fin m → ℝ)
    (M : H → H) (a : ℝ) (f : ℝ → H) (φ₀ : H) (u : ℝ → H) (v : ℕ → H)
    (T : ℝ) (n k : ℕ) :
    schemeThetaTilde hs η M a f φ₀ u v T n k =
      let τ := tau T n
      let c1 := schemeC1 hs η
      let c5 := schemeC5 hs η
      let c6 := schemeC6 hs η
      let c7 := schemeC7 hs η
      τ * ∑ i ∈ Finset.Icc 1 k,
        (c5 * schemeJ T n (solSecondDeriv T u) i (gridPt T n (i - 1)) +
          schemeJ T n (solSecondDeriv T u) i (gridPt T n (i + 1)) +
          a * c6 * schemeJ T n u i (gridPt T n (i - 1))) +
      τ * ∑ i ∈ Finset.Icc 1 k,
        (c7 * schemeJ T n f i (gridPt T n (i - 1)) + schemeJ T n f i (gridPt T n (i - 1))) +
      ∑ i ∈ Finset.Icc 1 k,
        ((∫ t in gridPt T n (i - 1)..gridPt T n (i + 1), schemeJ T n (solSecondDeriv T u) i t) +
          τ * a * ‖gridError T n u v i‖) +
      τ * (c1 * ‖opApplyOrZero A φ₀‖ + c6 * (‖f 0‖ + ‖M φ₀‖)) := by
  rfl

end Constants

/-! ### 5. Remainder Decomposition `(3.1)`–`(3.5)` and Chebyshev Error Representation -/

section ErrorRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Remainder term `r_{0,k} = (S - L) u(t_k)`. -/
noncomputable def schemeR0 {m : ℕ} (A : H →ₗ.[ℝ] H) (Aj : Fin m → H →ₗ.[ℝ] H)
    (η : Fin m → ℝ) (u : ℝ → H) (T : ℝ) (n k : ℕ) : H :=
  (schemeS Aj η (tau T n) - schemeL A (tau T n)) (u (gridPt T n k))

omit [CompleteSpace H] in
theorem schemeR0_def {m : ℕ} (A : H →ₗ.[ℝ] H) (Aj : Fin m → H →ₗ.[ℝ] H)
    (η : Fin m → ℝ) (u : ℝ → H) (T : ℝ) (n k : ℕ) :
    schemeR0 A Aj η u T n k =
      (schemeS Aj η (tau T n) - schemeL A (tau T n)) (u (gridPt T n k)) := by rfl

/-- Remainder term `r_{1,k} = (S - L) [u(t_k) - u(t_{k-1})]`. -/
noncomputable def schemeR1 {m : ℕ} (A : H →ₗ.[ℝ] H) (Aj : Fin m → H →ₗ.[ℝ] H)
    (η : Fin m → ℝ) (u : ℝ → H) (T : ℝ) (n k : ℕ) : H :=
  (schemeS Aj η (tau T n) - schemeL A (tau T n)) (u (gridPt T n k) - u (gridPt T n (k - 1)))

omit [CompleteSpace H] in
theorem schemeR1_def {m : ℕ} (A : H →ₗ.[ℝ] H) (Aj : Fin m → H →ₗ.[ℝ] H)
    (η : Fin m → ℝ) (u : ℝ → H) (T : ℝ) (n k : ℕ) :
    schemeR1 A Aj η u T n k =
      (schemeS Aj η (tau T n) - schemeL A (tau T n))
        (u (gridPt T n k) - u (gridPt T n (k - 1))) := by rfl

/-- Remainder term `r_{2,k} = A [u(t_{k+1}) - u(t_k)]`. -/
noncomputable def schemeR2 (A : H →ₗ.[ℝ] H) (u : ℝ → H) (T : ℝ) (n k : ℕ) : H :=
  solApplyA A u (gridPt T n (k + 1)) - solApplyA A u (gridPt T n k)

omit [CompleteSpace H] in
theorem schemeR2_def (A : H →ₗ.[ℝ] H) (u : ℝ → H) (T : ℝ) (n k : ℕ) :
    schemeR2 A u T n k = solApplyA A u (gridPt T n (k + 1)) - solApplyA A u (gridPt T n k) := by
  rfl

/-- Second-derivative Taylor remainder `r_{3,k}`. -/
noncomputable def schemeR3 (u : ℝ → H) (T : ℝ) (n k : ℕ) : H :=
  (∫ t in gridPt T n k..gridPt T n (k + 1),
    (gridPt T n (k + 1) - t) • (solSecondDeriv T u t - solSecondDeriv T u (gridPt T n k))) +
  (∫ t in gridPt T n (k - 1)..gridPt T n k,
    (t - gridPt T n (k - 1)) • (solSecondDeriv T u t - solSecondDeriv T u (gridPt T n k)))

omit [CompleteSpace H] in
theorem schemeR3_def (u : ℝ → H) (T : ℝ) (n k : ℕ) :
    schemeR3 u T n k =
      (∫ t in gridPt T n k..gridPt T n (k + 1),
        (gridPt T n (k + 1) - t) • (solSecondDeriv T u t - solSecondDeriv T u (gridPt T n k))) +
      (∫ t in gridPt T n (k - 1)..gridPt T n k,
        (t - gridPt T n (k - 1)) • (solSecondDeriv T u t - solSecondDeriv T u (gridPt T n k))) := by
  rfl

/-- Nonlinear forcing discrepancy `r_{4,k} = τ² [ψ_k - L f̃(t_k)]`. -/
noncomputable def schemeR4 {m : ℕ} (hm : 0 < m) (A : H →ₗ.[ℝ] H) (Aj : Fin m → H →ₗ.[ℝ] H)
    (η : Fin m → ℝ) (M : H → H) (f u : ℝ → H) (v : ℕ → H) (T : ℝ) (n k : ℕ) : H :=
  (tau T n ^ 2) • (schemePsi hm Aj η M f T n v k -
    schemeL A (tau T n) (schemeFTilde M f u (gridPt T n k)))

omit [CompleteSpace H] in
theorem schemeR4_def {m : ℕ} (hm : 0 < m) (A : H →ₗ.[ℝ] H) (Aj : Fin m → H →ₗ.[ℝ] H)
    (η : Fin m → ℝ) (M : H → H) (f u : ℝ → H) (v : ℕ → H) (T : ℝ) (n k : ℕ) :
    schemeR4 hm A Aj η M f u v T n k =
      (tau T n ^ 2) • (schemePsi hm Aj η M f T n v k -
        schemeL A (tau T n) (schemeFTilde M f u (gridPt T n k))) := by rfl

/-- Total error forcing `r_k = r_{0,k} + r_{1,k} - L(τ² r_{2,k} + r_{3,k}) + r_{4,k}`. -/
noncomputable def schemeR {m : ℕ} (hm : 0 < m) (A : H →ₗ.[ℝ] H) (Aj : Fin m → H →ₗ.[ℝ] H)
    (η : Fin m → ℝ) (M : H → H) (f u : ℝ → H) (v : ℕ → H) (T : ℝ) (n k : ℕ) : H :=
  schemeR0 A Aj η u T n k + schemeR1 A Aj η u T n k -
    schemeL A (tau T n) ((tau T n ^ 2) • schemeR2 A u T n k + schemeR3 u T n k) +
    schemeR4 hm A Aj η M f u v T n k

omit [CompleteSpace H] in
theorem schemeR_def {m : ℕ} (hm : 0 < m) (A : H →ₗ.[ℝ] H) (Aj : Fin m → H →ₗ.[ℝ] H)
    (η : Fin m → ℝ) (M : H → H) (f u : ℝ → H) (v : ℕ → H) (T : ℝ) (n k : ℕ) :
    schemeR hm A Aj η M f u v T n k =
      schemeR0 A Aj η u T n k + schemeR1 A Aj η u T n k -
        schemeL A (tau T n) ((tau T n ^ 2) • schemeR2 A u T n k + schemeR3 u T n k) +
        schemeR4 hm A Aj η M f u v T n k := by rfl

/-- Linearized residual term `ζ_i = (S_1 - I) f̃(t_i) + τ² A L f̃(t_i) = (S_1 - L) f̃(t_i)`. -/
noncomputable def schemeZeta {m : ℕ} (hm : 0 < m) (A : H →ₗ.[ℝ] H) (Aj : Fin m → H →ₗ.[ℝ] H)
    (η : Fin m → ℝ) (M : H → H) (f u : ℝ → H) (T : ℝ) (n i : ℕ) : H :=
  (schemeSj Aj η (tau T n) ⟨0, hm⟩ - schemeL A (tau T n)) (schemeFTilde M f u (gridPt T n i))

omit [CompleteSpace H] in
theorem schemeZeta_def {m : ℕ} (hm : 0 < m) (A : H →ₗ.[ℝ] H) (Aj : Fin m → H →ₗ.[ℝ] H)
    (η : Fin m → ℝ) (M : H → H) (f u : ℝ → H) (T : ℝ) (n i : ℕ) :
    schemeZeta hm A Aj η M f u T n i =
      (schemeSj Aj η (tau T n) ⟨0, hm⟩ - schemeL A (tau T n))
        (schemeFTilde M f u (gridPt T n i)) := by rfl

theorem schemeZeta_eq_split {m : ℕ} (hm : 0 < m) {A : H →ₗ.[ℝ] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 ≤ α)
    (Aj : Fin m → H →ₗ.[ℝ] H) (η : Fin m → ℝ) (M : H → H) (f u : ℝ → H)
    {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 0 < n) (i : ℕ) :
    schemeZeta hm A Aj η M f u T n i =
      (schemeSj Aj η (tau T n) ⟨0, hm⟩ - 1) (schemeFTilde M f u (gridPt T n i)) +
        (tau T n ^ 2) • A ⟨schemeL A (tau T n) (schemeFTilde M f u (gridPt T n i)),
          schemeL_mem_domain hA hA_lb hα (tau_pos hT hn).ne' _⟩ := by
  have hL := apply_schemeL_add hA hA_lb hα (tau_pos hT hn).ne'
    (schemeFTilde M f u (gridPt T n i))
  have hLx : schemeL A (tau T n) (schemeFTilde M f u (gridPt T n i)) =
      schemeFTilde M f u (gridPt T n i) -
        (tau T n ^ 2) • A ⟨schemeL A (tau T n) (schemeFTilde M f u (gridPt T n i)),
          schemeL_mem_domain hA hA_lb hα (tau_pos hT hn).ne' _⟩ :=
    eq_sub_of_add_eq hL
  rw [schemeZeta_def, sub_apply, sub_apply, one_apply_eq_self]
  conv_lhs => rw [hLx]
  abel

private lemma taylor_second_diff_integral {u : ℝ → H} {T : ℝ}
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hu' : ContinuousOn (solDeriv T u) (Set.Icc 0 T))
    (hu'' : ContinuousOn (solSecondDeriv T u) (Set.Icc 0 T))
    (hd1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (solDeriv T u t) (Set.Icc 0 T) t)
    (hd2 : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (solDeriv T u) (solSecondDeriv T u t) (Set.Icc 0 T) t)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ T)
    (hstep : c - b = b - a) :
    (∫ t in b..c, (c - t) • (solSecondDeriv T u t - solSecondDeriv T u b)) +
      (∫ t in a..b, (t - a) • (solSecondDeriv T u t - solSecondDeriv T u b)) =
      u c - (2 : ℝ) • u b + u a -
        ((c - b) ^ 2 / 2 + (b - a) ^ 2 / 2) • solSecondDeriv T u b := by
  have hIbc : Set.Icc b c ⊆ Set.Icc 0 T :=
    fun x hx ↦ ⟨ha.trans (hab.le.trans hx.1), hx.2.trans hc⟩
  have hIab : Set.Icc a b ⊆ Set.Icc 0 T :=
    fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans (hbc.le.trans hc)⟩
  have hlin_c : ContinuousOn (fun t : ℝ ↦ c - t) (Set.Icc b c) :=
    (continuous_const.sub continuous_id).continuousOn
  have hlin_a : ContinuousOn (fun t : ℝ ↦ t - a) (Set.Icc a b) :=
    (continuous_id.sub continuous_const).continuousOn
  have hint_c1 : IntervalIntegrable (fun t ↦ (c - t) • solSecondDeriv T u t)
      MeasureTheory.volume b c :=
    (hlin_c.smul (hu''.mono hIbc)).intervalIntegrable_of_Icc hbc.le
  have hint_c2 : IntervalIntegrable (fun t ↦ (c - t) • solSecondDeriv T u b)
      MeasureTheory.volume b c :=
    (hlin_c.smul continuousOn_const).intervalIntegrable_of_Icc hbc.le
  have hint_a1 : IntervalIntegrable (fun t ↦ (t - a) • solSecondDeriv T u t)
      MeasureTheory.volume a b :=
    (hlin_a.smul (hu''.mono hIab)).intervalIntegrable_of_Icc hab.le
  have hint_a2 : IntervalIntegrable (fun t ↦ (t - a) • solSecondDeriv T u b)
      MeasureTheory.volume a b :=
    (hlin_a.smul continuousOn_const).intervalIntegrable_of_Icc hab.le
  let Fc : ℝ → H := fun t ↦ (c - t) • solDeriv T u t + u t
  let Fa : ℝ → H := fun t ↦ (t - a) • solDeriv T u t - u t
  have hFc_cont : ContinuousOn Fc (Set.Icc b c) :=
    (hlin_c.smul (hu'.mono hIbc)).add (hu_cont.mono hIbc)
  have hFa_cont : ContinuousOn Fa (Set.Icc a b) :=
    (hlin_a.smul (hu'.mono hIab)).sub (hu_cont.mono hIab)
  have hFc_deriv : ∀ t ∈ Set.Ioo b c, HasDerivAt Fc ((c - t) • solSecondDeriv T u t) t := by
    intro t ht
    have ht_mem : t ∈ Set.Icc 0 T := hIbc ⟨ht.1.le, ht.2.le⟩
    have hnhds : Set.Icc 0 T ∈ nhds t := Icc_mem_nhds (ha.trans_lt (hab.trans ht.1))
      (ht.2.trans_le hc)
    have hd1_at := (hd1 t ht_mem).hasDerivAt hnhds
    have hd2_at := (hd2 t ht_mem).hasDerivAt hnhds
    have hlin_at : HasDerivAt (fun x ↦ c - x) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub c
    have hsum := (hlin_at.smul hd2_at).add hd1_at
    convert hsum using 1
    simp
  have hFa_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt Fa ((t - a) • solSecondDeriv T u t) t := by
    intro t ht
    have ht_mem : t ∈ Set.Icc 0 T := hIab ⟨ht.1.le, ht.2.le⟩
    have hnhds : Set.Icc 0 T ∈ nhds t := Icc_mem_nhds (ha.trans_lt ht.1)
      ((ht.2.trans hbc).trans_le hc)
    have hd1_at := (hd1 t ht_mem).hasDerivAt hnhds
    have hd2_at := (hd2 t ht_mem).hasDerivAt hnhds
    have hlin_at : HasDerivAt (fun x ↦ x - a) (1 : ℝ) t := by
      simpa using (hasDerivAt_id t).sub_const a
    have hsub := (hlin_at.smul hd2_at).sub hd1_at
    convert hsub using 1
    simp
  have hInt_c1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbc.le hFc_cont hFc_deriv
    hint_c1
  have hInt_a1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hFa_cont hFa_deriv
    hint_a1
  have hInt_c2 : (∫ t in b..c, (c - t) • solSecondDeriv T u b) =
      ((c - b) ^ 2 / 2) • solSecondDeriv T u b := by
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have hF : ∀ t ∈ Set.Icc b c,
        HasDerivAt (fun x ↦ -((c - x) ^ 2 / 2)) (c - t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x ↦ c - x) (-1 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_sub c
      have h2 := ((h1.pow 2).div_const 2).neg
      convert h2 using 1
      ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbc.le
      (by fun_prop) (fun t ht ↦ hF t ⟨ht.1.le, ht.2.le⟩)
      (continuous_const.sub continuous_id).continuousOn.intervalIntegrable
    simpa using heq
  have hInt_a2 : (∫ t in a..b, (t - a) • solSecondDeriv T u b) =
      ((b - a) ^ 2 / 2) • solSecondDeriv T u b := by
    rw [intervalIntegral.integral_smul_const]
    congr 1
    have hF : ∀ t ∈ Set.Icc a b,
        HasDerivAt (fun x ↦ (x - a) ^ 2 / 2) (t - a) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x ↦ x - a) (1 : ℝ) t := by
        simpa using (hasDerivAt_id t).sub_const a
      have h2 := (h1.pow 2).div_const 2
      convert h2 using 1
      ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (by fun_prop) (fun t ht ↦ hF t ⟨ht.1.le, ht.2.le⟩)
      (continuous_id.sub continuous_const).continuousOn.intervalIntegrable
    simpa using heq
  have hsplit_c : (∫ t in b..c, (c - t) • (solSecondDeriv T u t - solSecondDeriv T u b)) =
      (∫ t in b..c, (c - t) • solSecondDeriv T u t) -
        (∫ t in b..c, (c - t) • solSecondDeriv T u b) := by
    simp_rw [smul_sub]
    exact intervalIntegral.integral_sub hint_c1 hint_c2
  have hsplit_a : (∫ t in a..b, (t - a) • (solSecondDeriv T u t - solSecondDeriv T u b)) =
      (∫ t in a..b, (t - a) • solSecondDeriv T u t) -
        (∫ t in a..b, (t - a) • solSecondDeriv T u b) := by
    simp_rw [smul_sub]
    exact intervalIntegral.integral_sub hint_a1 hint_a2
  rw [hsplit_c, hsplit_a, hInt_c1, hInt_c2, hInt_a1, hInt_a2]
  dsimp only [Fc, Fa]
  simp only [sub_self, zero_smul, zero_add, hstep]
  rw [add_smul, two_smul]
  abel

/-- Exact solution difference identity `(E1.5)`–`(E1.7)`:
`u(t_{k+1}) - 2 L u(t_k) + L u(t_{k-1}) = τ² L (f̃(t_k) + r_{2,k}) + L r_{3,k}`. -/
theorem exactSol_difference_eq {A : H →ₗ.[ℝ] H} {α : ℝ}
    (hA : IsSelfAdjoint A) (hA_lb : A.HasLowerBound α) (hα : 0 < α)
    {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H} {T : ℝ} (hT : 0 < T)
    {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    u (gridPt T n (k + 1)) - (2 : ℝ) • schemeL A (tau T n) (u (gridPt T n k)) +
        schemeL A (tau T n) (u (gridPt T n (k - 1))) =
      (tau T n ^ 2) • schemeL A (tau T n) (schemeFTilde M f u (gridPt T n k) +
        schemeR2 A u T n k) + schemeL A (tau T n) (schemeR3 u T n k) := by
  have hn : 0 < n := lt_of_lt_of_le hk1 hkn.le
  have hτ : 0 < tau T n := tau_pos hT hn
  have ha : 0 ≤ gridPt T n (k - 1) := by
    rw [gridPt_def]; positivity
  have hab : gridPt T n (k - 1) < gridPt T n k := by
    rw [gridPt_def, gridPt_def]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) hτ
  have hbc : gridPt T n k < gridPt T n (k + 1) := by
    rw [gridPt_def, gridPt_def]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega)) hτ
  have hc : gridPt T n (k + 1) ≤ T :=
    (gridPt_mem_Icc hT hn hkn).2
  have hd1 : gridPt T n (k + 1) - gridPt T n k = tau T n := gridPt_succ_sub T n k
  have hd2 : gridPt T n k - gridPt T n (k - 1) = tau T n := gridPt_sub_pred T n hk1
  have htay := taylor_second_diff_integral (hu.continuousOn_u hT)
    (hu.continuousOn_solDeriv hT) (hu.continuousOn_solSecondDeriv hT)
    (fun t ht ↦ hu.hasDerivWithinAt_solDeriv hT ht)
    (fun t ht ↦ hu.hasDerivWithinAt_solSecondDeriv hT ht) ha hab hbc hc (hd1.trans hd2.symm)
  have hcoef : (gridPt T n (k + 1) - gridPt T n k) ^ 2 / 2 +
      (gridPt T n k - gridPt T n (k - 1)) ^ 2 / 2 = tau T n ^ 2 := by
    rw [hd1, hd2]; ring
  rw [hcoef] at htay
  change schemeR3 u T n k = u (gridPt T n (k + 1)) - (2 : ℝ) • u (gridPt T n k) +
      u (gridPt T n (k - 1)) - (tau T n ^ 2) • solSecondDeriv T u (gridPt T n k) at htay
  have hk_mem : gridPt T n k ∈ Set.Icc 0 T := gridPt_mem_Icc hT hn (by omega)
  have hk1_mem : gridPt T n (k + 1) ∈ Set.Icc 0 T := gridPt_mem_Icc hT hn hkn
  have hpde := hu.pde_eq hT hk_mem
  have hpde' : solSecondDeriv T u (gridPt T n k) + solApplyA A u (gridPt T n k) =
      schemeFTilde M f u (gridPt T n k) := by
    rw [schemeFTilde_def, ← hpde]; abel
  have hu_k1 : u (gridPt T n (k + 1)) ∈ A.domain := hu.mem_domain hk1_mem
  have hu_k : u (gridPt T n k) ∈ A.domain := hu.mem_domain hk_mem
  have hr2 : schemeR2 A u T n k =
      A ⟨u (gridPt T n (k + 1)), hu_k1⟩ - A ⟨u (gridPt T n k), hu_k⟩ := by
    rw [schemeR2_def, solApplyA_def, solApplyA_def,
      opApplyOrZero_of_mem hu_k1, opApplyOrZero_of_mem hu_k]
  have hr2_add : solApplyA A u (gridPt T n k) + schemeR2 A u T n k =
      A ⟨u (gridPt T n (k + 1)), hu_k1⟩ := by
    rw [solApplyA_def, opApplyOrZero_of_mem hu_k, hr2]; abel
  have hmain : u (gridPt T n (k + 1)) + (tau T n ^ 2) • A ⟨u (gridPt T n (k + 1)), hu_k1⟩ -
      (2 : ℝ) • u (gridPt T n k) + u (gridPt T n (k - 1)) =
      (tau T n ^ 2) • (schemeFTilde M f u (gridPt T n k) + schemeR2 A u T n k) +
        schemeR3 u T n k := by
    rw [← hr2_add, htay, ← hpde']
    simp only [smul_add]
    abel
  have hL_apply := congrArg (schemeL A (tau T n)) hmain
  have hL_k1 : schemeL A (tau T n) (u (gridPt T n (k + 1)) +
      (tau T n ^ 2) • A ⟨u (gridPt T n (k + 1)), hu_k1⟩) = u (gridPt T n (k + 1)) :=
    schemeL_apply_add hA hA_lb hα.le hτ.ne' ⟨u (gridPt T n (k + 1)), hu_k1⟩
  conv_lhs at hL_apply =>
    rw [map_add, map_sub, map_smul, hL_k1]
  conv_rhs at hL_apply =>
    rw [map_add, map_smul]
  exact hL_apply

/-- Fundamental three-layer error equation `(E1.11)`:
`z_{k+1} - 2 S z_k + S z_{k-1} = r_k` for all `1 ≤ k < n`. -/
theorem error_difference_eq {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ} (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H}
    {T : ℝ} (hT : 0 < T) {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    {n : ℕ} {v : ℕ → H} (hv : IsParallelSchemeRec Aj η M f T n v)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    gridError T n u v (k + 1) - (2 : ℝ) • schemeS Aj η (tau T n) (gridError T n u v k) +
        schemeS Aj η (tau T n) (gridError T n u v (k - 1)) =
      schemeR hs.hm_pos A Aj η M f u v T n k := by
  have hv_k := parallelScheme_eq hs hη (hv k hk1 hkn)
  have hu_k :=
    exactSol_difference_eq hs.isSelfAdjoint_A hs.hasLowerBound_A hs.alpha_pos hT hu hk1 hkn
  simp only [gridError_def, map_sub]
  set hL := schemeL A (tau T n)
  set hS := schemeS Aj η (tau T n)
  have hdiff := congrArg₂ (· - ·) hv_k hu_k
  calc (v (k + 1) - u (gridPt T n (k + 1))) -
        (2 : ℝ) • (hS (v k) - hS (u (gridPt T n k))) +
        (hS (v (k - 1)) - hS (u (gridPt T n (k - 1))))
      = (v (k + 1) - (2 : ℝ) • hS (v k) + hS (v (k - 1))) -
          (u (gridPt T n (k + 1)) - (2 : ℝ) • hL (u (gridPt T n k)) +
            hL (u (gridPt T n (k - 1)))) +
          ((2 : ℝ) • (hS - hL) (u (gridPt T n k)) - (hS - hL) (u (gridPt T n (k - 1)))) := by
            simp only [sub_apply, two_smul]
            abel
    _ = ((tau T n ^ 2) • schemePsi hs.hm_pos Aj η M f T n v k -
          ((tau T n ^ 2) • hL (schemeFTilde M f u (gridPt T n k) + schemeR2 A u T n k) +
            hL (schemeR3 u T n k))) +
          ((2 : ℝ) • (hS - hL) (u (gridPt T n k)) - (hS - hL) (u (gridPt T n (k - 1)))) := by
            rw [hdiff]
    _ = schemeR hs.hm_pos A Aj η M f u v T n k := by
            rw [schemeR_def, schemeR0_def, schemeR1_def, schemeR4_def]
            have hr1_eq : (hS - hL) (u (gridPt T n k) - u (gridPt T n (k - 1))) =
                (hS - hL) (u (gridPt T n k)) - (hS - hL) (u (gridPt T n (k - 1))) :=
              (hS - hL).map_sub _ _
            change _ = (hS - hL) (u (gridPt T n k)) +
              (hS - hL) (u (gridPt T n k) - u (gridPt T n (k - 1))) -
              hL ((tau T n ^ 2) • schemeR2 A u T n k + schemeR3 u T n k) +
              (tau T n ^ 2) • (schemePsi hs.hm_pos Aj η M f T n v k -
                hL (schemeFTilde M f u (gridPt T n k)))
            rw [hr1_eq]
            simp only [map_add, map_smul, smul_add, smul_sub, two_smul]
            abel

/-- Explicit Chebyshev propagator representation `(E1.25)` of the grid error `z_{k+1}` for all
`k < n`. -/
theorem error_chebyshev_rep {m : ℕ} {A : H →ₗ.[ℝ] H} {α : ℝ}
    {Aj : Fin m → H →ₗ.[ℝ] H} {αj : Fin m → ℝ} (hs : IsEllipticSplitting A α Aj αj)
    {η : Fin m → ℝ} (hη : IsSchemeWeights η) {M : H → H} {f : ℝ → H} {φ₀ φ₁ : H}
    {T : ℝ} (hT : 0 < T) {u : ℝ → H} (hu : IsClassicalHyperbolicSolution A M f φ₀ φ₁ T u)
    {n : ℕ} {v : ℕ → H} (hv : IsParallelSchemeRec Aj η M f T n v)
    {k : ℕ} (hkn : k < n) :
    gridError T n u v (k + 1) =
      schemeRk Aj η (tau T n) (k : ℤ) (gridError T n u v 1) -
        (schemeRk Aj η (tau T n) ((k : ℤ) - 1) * schemeS Aj η (tau T n))
          (gridError T n u v 0) +
        ∑ i ∈ Finset.Icc 1 k,
          schemeRk Aj η (tau T n) ((k : ℤ) - (i : ℤ))
            (schemeR hs.hm_pos A Aj η M f u v T n i) := by
  exact threeLayerRecurrence_chebyshevPropOp_of_sq (schemeB_sq hs hη (tau T n)) k fun i hi ↦
    error_difference_eq hs hη hT hu hv (Finset.mem_Icc.mp hi).1
      (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 hkn)

end ErrorRepresentation

end Papers.arxiv_2202_12381
