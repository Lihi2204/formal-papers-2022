module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuanyang Hu and Chengxia Lei, "Monotone methods for semilinear parabolic and elliptic equations on
graphs", arXiv:2208.06637 (2022-08-13), https://arxiv.org/abs/2208.06637. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_06637.LinearParabolic
public import Papers.arxiv_2208_06637.StrongMaximumPrinciples

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Monotone Iterative Method for the Semilinear Parabolic Cauchy Problem (`arxiv-2208.06637`)

Upper and lower solutions method for the semilinear parabolic Cauchy problem
$u_t - \Delta_V u = f(x, t, u)$ on $V \times (0, T]$ with $u(x, 0) = u_0(x)$ on $V$, together
with its global $[0, \infty)$ gluing corollary on finite connected weighted graphs $G = (V, E)$,
formalized under standard Lean axioms.

## Main declarations

- **Finite-horizon predicates**: `IsParabolicCauchyUpperSol`, `IsParabolicCauchyLowerSol`,
  `IsParabolicCauchySol`, together with `_def`/`_iff` lemmas and `.isUpperSol`/`.isLowerSol`.
- **Global predicates**: `IsGlobalParabolicCauchyUpperSol`, `IsGlobalParabolicCauchyLowerSol`,
  `IsGlobalParabolicCauchySol`, together with `_def`/`_iff` lemmas, `.isUpperSol`/`.isLowerSol`,
  and `.toFinite` restrictions.
- **Compact range bounds**: `exists_parabolic_cauchy_bounds`.
- **Ordering theorem**: `parabolic_cauchy_ordering`.
- **Monotone iteration theorem**: `parabolic_cauchy_monotone_method`.
- **Global gluing corollary**: `parabolic_cauchy_global_exists_unique_of_bounds`.

## Source correspondence

Section 4.1.2 (Definition at L1034, Theorem `\label{oc}`, and Theorem `\label{sxc}`) of
`sx1f.tex`, together with the global $[0, \infty)$ gluing
corollary used in Section 5.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_06637

open SimpleGraph MeasureTheory
open scoped Topology

/-! ### Upper, Lower, and Classical Solutions of the Parabolic Cauchy Problem -/

section ParabolicCauchyDefs

variable {V : Type*} [Fintype V] {ω : V → V → ℝ} {μ : V → ℝ}

/-- An upper solution (supersolution) of the semilinear parabolic Cauchy problem
$u_t - \Delta_V u = f(x, t, u)$ on $V \times (0, T]$ with initial datum $u_0$. -/
def IsParabolicCauchyUpperSol (ω : V → V → ℝ) (μ : V → ℝ) (T : ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) : Prop :=
  IsParabolicC1 Finset.univ (Set.Icc 0 T) u u' ∧
  (∀ x : V, ∀ t ∈ Set.Ioc 0 T,
    f x t (u x t) ≤ u' x t - laplacianV ω μ (fun y ↦ u y t) x) ∧
  (∀ x : V, u₀ x ≤ u x 0)

/-- Definitional unfolding of `IsParabolicCauchyUpperSol`. -/
lemma isParabolicCauchyUpperSol_def (ω : V → V → ℝ) (μ : V → ℝ) (T : ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) :
    IsParabolicCauchyUpperSol ω μ T f u₀ u u' =
      (IsParabolicC1 Finset.univ (Set.Icc 0 T) u u' ∧
        (∀ x : V, ∀ t ∈ Set.Ioc 0 T,
          f x t (u x t) ≤ u' x t - laplacianV ω μ (fun y ↦ u y t) x) ∧
        (∀ x : V, u₀ x ≤ u x 0)) := rfl

/-- Characterization of `IsParabolicCauchyUpperSol`. -/
@[simp, grind =] lemma isParabolicCauchyUpperSol_iff (ω : V → V → ℝ) (μ : V → ℝ) (T : ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) :
    IsParabolicCauchyUpperSol ω μ T f u₀ u u' ↔
      IsParabolicC1 Finset.univ (Set.Icc 0 T) u u' ∧
        (∀ x : V, ∀ t ∈ Set.Ioc 0 T,
          f x t (u x t) ≤ u' x t - laplacianV ω μ (fun y ↦ u y t) x) ∧
        (∀ x : V, u₀ x ≤ u x 0) := Iff.rfl

/-- A lower solution (subsolution) of the semilinear parabolic Cauchy problem
$u_t - \Delta_V u = f(x, t, u)$ on $V \times (0, T]$ with initial datum $u_0$. -/
def IsParabolicCauchyLowerSol (ω : V → V → ℝ) (μ : V → ℝ) (T : ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) : Prop :=
  IsParabolicC1 Finset.univ (Set.Icc 0 T) u u' ∧
  (∀ x : V, ∀ t ∈ Set.Ioc 0 T,
    u' x t - laplacianV ω μ (fun y ↦ u y t) x ≤ f x t (u x t)) ∧
  (∀ x : V, u x 0 ≤ u₀ x)

/-- Definitional unfolding of `IsParabolicCauchyLowerSol`. -/
lemma isParabolicCauchyLowerSol_def (ω : V → V → ℝ) (μ : V → ℝ) (T : ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) :
    IsParabolicCauchyLowerSol ω μ T f u₀ u u' =
      (IsParabolicC1 Finset.univ (Set.Icc 0 T) u u' ∧
        (∀ x : V, ∀ t ∈ Set.Ioc 0 T,
          u' x t - laplacianV ω μ (fun y ↦ u y t) x ≤ f x t (u x t)) ∧
        (∀ x : V, u x 0 ≤ u₀ x)) := rfl

/-- Characterization of `IsParabolicCauchyLowerSol`. -/
@[simp, grind =] lemma isParabolicCauchyLowerSol_iff (ω : V → V → ℝ) (μ : V → ℝ) (T : ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) :
    IsParabolicCauchyLowerSol ω μ T f u₀ u u' ↔
      IsParabolicC1 Finset.univ (Set.Icc 0 T) u u' ∧
        (∀ x : V, ∀ t ∈ Set.Ioc 0 T,
          u' x t - laplacianV ω μ (fun y ↦ u y t) x ≤ f x t (u x t)) ∧
        (∀ x : V, u x 0 ≤ u₀ x) := Iff.rfl

/-- A classical $C^1(V \times [0, T])$ solution of the semilinear parabolic Cauchy problem
$u_t - \Delta_V u = f(x, t, u)$ on $V \times (0, T]$ with initial datum $u_0$. -/
def IsParabolicCauchySol (ω : V → V → ℝ) (μ : V → ℝ) (T : ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) : Prop :=
  IsParabolicC1 Finset.univ (Set.Icc 0 T) u u' ∧
  (∀ x : V, ∀ t ∈ Set.Ioc 0 T,
    u' x t - laplacianV ω μ (fun y ↦ u y t) x = f x t (u x t)) ∧
  (∀ x : V, u x 0 = u₀ x)

/-- Definitional unfolding of `IsParabolicCauchySol`. -/
lemma isParabolicCauchySol_def (ω : V → V → ℝ) (μ : V → ℝ) (T : ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) :
    IsParabolicCauchySol ω μ T f u₀ u u' =
      (IsParabolicC1 Finset.univ (Set.Icc 0 T) u u' ∧
        (∀ x : V, ∀ t ∈ Set.Ioc 0 T,
          u' x t - laplacianV ω μ (fun y ↦ u y t) x = f x t (u x t)) ∧
        (∀ x : V, u x 0 = u₀ x)) := rfl

/-- Characterization of `IsParabolicCauchySol`. -/
@[simp, grind =] lemma isParabolicCauchySol_iff (ω : V → V → ℝ) (μ : V → ℝ) (T : ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) :
    IsParabolicCauchySol ω μ T f u₀ u u' ↔
      IsParabolicC1 Finset.univ (Set.Icc 0 T) u u' ∧
        (∀ x : V, ∀ t ∈ Set.Ioc 0 T,
          u' x t - laplacianV ω μ (fun y ↦ u y t) x = f x t (u x t)) ∧
        (∀ x : V, u x 0 = u₀ x) := Iff.rfl

/-- Every solution of the parabolic Cauchy problem is an upper solution. -/
lemma IsParabolicCauchySol.isUpperSol {T : ℝ} {f : V → ℝ → ℝ → ℝ} {u₀ : V → ℝ}
    {u u' : V → ℝ → ℝ} (hu : IsParabolicCauchySol ω μ T f u₀ u u') :
    IsParabolicCauchyUpperSol ω μ T f u₀ u u' :=
  ⟨hu.1, fun x t ht ↦ (hu.2.1 x t ht).ge, fun x ↦ (hu.2.2 x).ge⟩

/-- Every solution of the parabolic Cauchy problem is a lower solution. -/
lemma IsParabolicCauchySol.isLowerSol {T : ℝ} {f : V → ℝ → ℝ → ℝ} {u₀ : V → ℝ}
    {u u' : V → ℝ → ℝ} (hu : IsParabolicCauchySol ω μ T f u₀ u u') :
    IsParabolicCauchyLowerSol ω μ T f u₀ u u' :=
  ⟨hu.1, fun x t ht ↦ (hu.2.1 x t ht).le, fun x ↦ (hu.2.2 x).le⟩

/-- A global upper solution of the semilinear parabolic Cauchy problem on
$V \times [0, \infty)$. -/
def IsGlobalParabolicCauchyUpperSol (ω : V → V → ℝ) (μ : V → ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) : Prop :=
  IsParabolicC1 Finset.univ (Set.Ici 0) u u' ∧
  (∀ x : V, ∀ t : ℝ, 0 < t →
    f x t (u x t) ≤ u' x t - laplacianV ω μ (fun y ↦ u y t) x) ∧
  (∀ x : V, u₀ x ≤ u x 0)

/-- Definitional unfolding of `IsGlobalParabolicCauchyUpperSol`. -/
lemma isGlobalParabolicCauchyUpperSol_def (ω : V → V → ℝ) (μ : V → ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) :
    IsGlobalParabolicCauchyUpperSol ω μ f u₀ u u' =
      (IsParabolicC1 Finset.univ (Set.Ici 0) u u' ∧
        (∀ x : V, ∀ t : ℝ, 0 < t →
          f x t (u x t) ≤ u' x t - laplacianV ω μ (fun y ↦ u y t) x) ∧
        (∀ x : V, u₀ x ≤ u x 0)) := rfl

/-- Characterization of `IsGlobalParabolicCauchyUpperSol`. -/
@[simp, grind =] lemma isGlobalParabolicCauchyUpperSol_iff (ω : V → V → ℝ) (μ : V → ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) :
    IsGlobalParabolicCauchyUpperSol ω μ f u₀ u u' ↔
      IsParabolicC1 Finset.univ (Set.Ici 0) u u' ∧
        (∀ x : V, ∀ t : ℝ, 0 < t →
          f x t (u x t) ≤ u' x t - laplacianV ω μ (fun y ↦ u y t) x) ∧
        (∀ x : V, u₀ x ≤ u x 0) := Iff.rfl

/-- A global lower solution of the semilinear parabolic Cauchy problem on
$V \times [0, \infty)$. -/
def IsGlobalParabolicCauchyLowerSol (ω : V → V → ℝ) (μ : V → ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) : Prop :=
  IsParabolicC1 Finset.univ (Set.Ici 0) u u' ∧
  (∀ x : V, ∀ t : ℝ, 0 < t →
    u' x t - laplacianV ω μ (fun y ↦ u y t) x ≤ f x t (u x t)) ∧
  (∀ x : V, u x 0 ≤ u₀ x)

/-- Definitional unfolding of `IsGlobalParabolicCauchyLowerSol`. -/
lemma isGlobalParabolicCauchyLowerSol_def (ω : V → V → ℝ) (μ : V → ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) :
    IsGlobalParabolicCauchyLowerSol ω μ f u₀ u u' =
      (IsParabolicC1 Finset.univ (Set.Ici 0) u u' ∧
        (∀ x : V, ∀ t : ℝ, 0 < t →
          u' x t - laplacianV ω μ (fun y ↦ u y t) x ≤ f x t (u x t)) ∧
        (∀ x : V, u x 0 ≤ u₀ x)) := rfl

/-- Characterization of `IsGlobalParabolicCauchyLowerSol`. -/
@[simp, grind =] lemma isGlobalParabolicCauchyLowerSol_iff (ω : V → V → ℝ) (μ : V → ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) :
    IsGlobalParabolicCauchyLowerSol ω μ f u₀ u u' ↔
      IsParabolicC1 Finset.univ (Set.Ici 0) u u' ∧
        (∀ x : V, ∀ t : ℝ, 0 < t →
          u' x t - laplacianV ω μ (fun y ↦ u y t) x ≤ f x t (u x t)) ∧
        (∀ x : V, u x 0 ≤ u₀ x) := Iff.rfl

/-- A global classical $C^1(V \times [0, \infty))$ solution of the semilinear parabolic Cauchy
problem $u_t - \Delta_V u = f(x, t, u)$ with initial datum $u_0$. -/
def IsGlobalParabolicCauchySol (ω : V → V → ℝ) (μ : V → ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) : Prop :=
  IsParabolicC1 Finset.univ (Set.Ici 0) u u' ∧
  (∀ x : V, ∀ t : ℝ, 0 < t →
    u' x t - laplacianV ω μ (fun y ↦ u y t) x = f x t (u x t)) ∧
  (∀ x : V, u x 0 = u₀ x)

/-- Definitional unfolding of `IsGlobalParabolicCauchySol`. -/
lemma isGlobalParabolicCauchySol_def (ω : V → V → ℝ) (μ : V → ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) :
    IsGlobalParabolicCauchySol ω μ f u₀ u u' =
      (IsParabolicC1 Finset.univ (Set.Ici 0) u u' ∧
        (∀ x : V, ∀ t : ℝ, 0 < t →
          u' x t - laplacianV ω μ (fun y ↦ u y t) x = f x t (u x t)) ∧
        (∀ x : V, u x 0 = u₀ x)) := rfl

/-- Characterization of `IsGlobalParabolicCauchySol`. -/
@[simp, grind =] lemma isGlobalParabolicCauchySol_iff (ω : V → V → ℝ) (μ : V → ℝ)
    (f : V → ℝ → ℝ → ℝ) (u₀ : V → ℝ) (u u' : V → ℝ → ℝ) :
    IsGlobalParabolicCauchySol ω μ f u₀ u u' ↔
      IsParabolicC1 Finset.univ (Set.Ici 0) u u' ∧
        (∀ x : V, ∀ t : ℝ, 0 < t →
          u' x t - laplacianV ω μ (fun y ↦ u y t) x = f x t (u x t)) ∧
        (∀ x : V, u x 0 = u₀ x) := Iff.rfl

/-- Every global solution of the parabolic Cauchy problem is a global upper solution. -/
lemma IsGlobalParabolicCauchySol.isUpperSol {f : V → ℝ → ℝ → ℝ} {u₀ : V → ℝ}
    {u u' : V → ℝ → ℝ} (hu : IsGlobalParabolicCauchySol ω μ f u₀ u u') :
    IsGlobalParabolicCauchyUpperSol ω μ f u₀ u u' :=
  ⟨hu.1, fun x t ht ↦ (hu.2.1 x t ht).ge, fun x ↦ (hu.2.2 x).ge⟩

/-- Every global solution of the parabolic Cauchy problem is a global lower solution. -/
lemma IsGlobalParabolicCauchySol.isLowerSol {f : V → ℝ → ℝ → ℝ} {u₀ : V → ℝ}
    {u u' : V → ℝ → ℝ} (hu : IsGlobalParabolicCauchySol ω μ f u₀ u u') :
    IsGlobalParabolicCauchyLowerSol ω μ f u₀ u u' :=
  ⟨hu.1, fun x t ht ↦ (hu.2.1 x t ht).le, fun x ↦ (hu.2.2 x).le⟩

/-- Restrict a global parabolic Cauchy upper solution to a finite horizon $[0, T]$. -/
lemma IsGlobalParabolicCauchyUpperSol.toFinite {f : V → ℝ → ℝ → ℝ} {u₀ : V → ℝ}
    {u u' : V → ℝ → ℝ} (hu : IsGlobalParabolicCauchyUpperSol ω μ f u₀ u u') (T : ℝ) :
    IsParabolicCauchyUpperSol ω μ T f u₀ u u' :=
  ⟨hu.1.mono Finset.Subset.rfl Set.Icc_subset_Ici_self,
    fun x t ht ↦ hu.2.1 x t ht.1, hu.2.2⟩

/-- Restrict a global parabolic Cauchy lower solution to a finite horizon $[0, T]$. -/
lemma IsGlobalParabolicCauchyLowerSol.toFinite {f : V → ℝ → ℝ → ℝ} {u₀ : V → ℝ}
    {u u' : V → ℝ → ℝ} (hu : IsGlobalParabolicCauchyLowerSol ω μ f u₀ u u') (T : ℝ) :
    IsParabolicCauchyLowerSol ω μ T f u₀ u u' :=
  ⟨hu.1.mono Finset.Subset.rfl Set.Icc_subset_Ici_self,
    fun x t ht ↦ hu.2.1 x t ht.1, hu.2.2⟩

/-- Restrict a global parabolic Cauchy solution to a finite horizon $[0, T]$. -/
lemma IsGlobalParabolicCauchySol.toFinite {f : V → ℝ → ℝ → ℝ} {u₀ : V → ℝ}
    {u u' : V → ℝ → ℝ} (hu : IsGlobalParabolicCauchySol ω μ f u₀ u u') (T : ℝ) :
    IsParabolicCauchySol ω μ T f u₀ u u' :=
  ⟨hu.1.mono Finset.Subset.rfl Set.Icc_subset_Ici_self,
    fun x t ht ↦ hu.2.1 x t ht.1, hu.2.2⟩

end ParabolicCauchyDefs

/-! ### Private Analytic Helpers for Bounds, Continuity, and Integral Convergence -/

section Helpers

variable {V : Type*} [Fintype V] {ω : V → V → ℝ} {μ : V → ℝ}

private lemma exists_bounds_of_isParabolicC0 {T : ℝ} {w : V → ℝ → ℝ}
    (hw : IsParabolicC0 Finset.univ (Set.Icc 0 T) w) :
    ∃ a b : ℝ, ∀ x : V, ∀ t ∈ Set.Icc 0 T, w x t ∈ Set.Icc a b := by
  by_cases hne : Nonempty V ∧ 0 ≤ T
  · obtain ⟨_, hT⟩ := hne
    have hmin : ∀ x : V, ∃ t ∈ Set.Icc 0 T, IsMinOn (w x) (Set.Icc 0 T) t :=
      fun x ↦ isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT⟩ (hw x (Finset.mem_univ x))
    have hmax : ∀ x : V, ∃ t ∈ Set.Icc 0 T, IsMaxOn (w x) (Set.Icc 0 T) t :=
      fun x ↦ isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ (hw x (Finset.mem_univ x))
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun x ↦ w x (hmin x).choose),
      Finset.univ.sup' Finset.univ_nonempty (fun x ↦ w x (hmax x).choose), fun x t ht ↦ ?_⟩
    exact ⟨(Finset.inf'_le (fun x ↦ w x (hmin x).choose) (Finset.mem_univ x)).trans
        ((hmin x).choose_spec.2 ht),
      ((hmax x).choose_spec.2 ht).trans
        (Finset.le_sup' (fun x ↦ w x (hmax x).choose) (Finset.mem_univ x))⟩
  · exact ⟨0, 0, fun x _ ht ↦ (hne ⟨⟨x⟩, ht.1.trans ht.2⟩).elim⟩

private lemma continuousOn_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) I) : ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) I := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t from
      funext fun t ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_laplacianV {I : Set ℝ} {w : V → ℝ → ℝ}
    (hw : IsParabolicC0 Finset.univ I w) (x : V) :
    ContinuousOn (fun t ↦ laplacianV ω μ (fun y ↦ w y t) x) I := by
  simp only [laplacianV_def]
  exact continuousOn_sum_real Finset.univ fun y _ ↦
    ((hw y (Finset.mem_univ y)).sub (hw x (Finset.mem_univ x))).mul continuousOn_const

private lemma continuousOn_comp_f {I : Set ℝ} {η_low η_up : ℝ} {f : V → ℝ → ℝ → ℝ}
    {w : V → ℝ → ℝ}
    (hf_cont : ∀ x : V, ContinuousOn (fun p : ℝ × ℝ ↦ f x p.1 p.2) (I ×ˢ Set.Icc η_low η_up))
    (hw : IsParabolicC0 Finset.univ I w)
    (hbnd : ∀ x : V, ∀ t ∈ I, w x t ∈ Set.Icc η_low η_up) (x : V) :
    ContinuousOn (fun t ↦ f x t (w x t)) I :=
  (hf_cont x).comp (continuousOn_id.prodMk (hw x (Finset.mem_univ x)))
    (fun t ht ↦ ⟨ht, hbnd x t ht⟩)

private lemma integral_eq_sub_of_isParabolicC1 {T : ℝ} {w w' : V → ℝ → ℝ}
    (hw : IsParabolicC1 Finset.univ (Set.Icc 0 T) w w') (x : V) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ s in (0 : ℝ)..t, w' x s = w x t - w x 0 := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hcont : ContinuousOn (w x) (Set.Icc 0 t) :=
    (hw.isParabolicC0 x (Finset.mem_univ x)).mono hsub
  have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (w x) (w' x s) s := fun s hs ↦ by
    have hsT : s ∈ Set.Icc 0 T := hsub ⟨hs.1.le, hs.2.le⟩
    have hnhds : Set.Icc 0 T ∈ 𝓝 s :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hs.1, hs.2.trans_le ht.2⟩)
        Set.Ioo_subset_Icc_self
    exact (hw.hasDerivWithinAt (Finset.mem_univ x) hsT).hasDerivAt hnhds
  have hint : IntervalIntegrable (w' x) volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸
      (hw.continuousOn_deriv (Finset.mem_univ x)).mono hsub).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont hderiv hint

private lemma parabolicCauchySol_deriv_eq_at_zero {T : ℝ} (hT : 0 < T)
    {η_low η_up : ℝ} {f : V → ℝ → ℝ → ℝ} {u₀ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsParabolicCauchySol ω μ T f u₀ u u')
    (hbnd : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u x t ∈ Set.Icc η_low η_up)
    (hf_cont : ∀ x : V,
      ContinuousOn (fun p : ℝ × ℝ ↦ f x p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc η_low η_up))
    (x : V) :
    u' x 0 = laplacianV ω μ (fun y ↦ u y 0) x + f x 0 (u x 0) := by
  let g : ℝ → ℝ := fun t ↦ laplacianV ω μ (fun y ↦ u y t) x + f x t (u x t)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (continuousOn_laplacianV hu.1.isParabolicC0 x).add
      (continuousOn_comp_f hf_cont hu.1.isParabolicC0 hbnd x)
  have hne : (𝓝[Set.Ioc 0 T] (0 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hT.ne]
    exact ⟨le_rfl, hT.le⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have ht1 : Filter.Tendsto (u' x) (𝓝[Set.Ioc 0 T] 0) (𝓝 (u' x 0)) :=
    ((hu.1.continuousOn_deriv (Finset.mem_univ x)) 0 h0).mono_left
      (nhdsWithin_mono 0 Set.Ioc_subset_Icc_self)
  have ht2 : Filter.Tendsto g (𝓝[Set.Ioc 0 T] 0) (𝓝 (g 0)) :=
    (hg_cont 0 h0).mono_left (nhdsWithin_mono 0 Set.Ioc_subset_Icc_self)
  have heq : u' x =ᶠ[𝓝[Set.Ioc 0 T] 0] g :=
    eventually_nhdsWithin_of_forall fun t ht ↦ by
      dsimp only [g]; linarith [hu.2.1 x t ht]
  exact tendsto_nhds_unique ht1 (ht2.congr' heq.symm)

private lemma isParabolicCauchySol_mono {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {f : V → ℝ → ℝ → ℝ} {u₀ : V → ℝ} {u u' : V → ℝ → ℝ}
    (hu : IsParabolicCauchySol ω μ T₂ f u₀ u u') :
    IsParabolicCauchySol ω μ T₁ f u₀ u u' :=
  ⟨hu.1.mono Finset.Subset.rfl (Set.Icc_subset_Icc_right hT),
    fun x t ht ↦ hu.2.1 x t ⟨ht.1, ht.2.trans hT⟩, hu.2.2⟩

end Helpers

/-! ### Compact Range Bounds and Ordering of Upper and Lower Solutions -/

section Ordering

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- Any two continuous space-time functions on $V \times [0, T]$ are jointly bounded inside a
compact interval $[\sigma, A]$. -/
theorem exists_parabolic_cauchy_bounds {T : ℝ} {u_low u_up : V → ℝ → ℝ}
    (hlow : IsParabolicC0 Finset.univ (Set.Icc 0 T) u_low)
    (hup : IsParabolicC0 Finset.univ (Set.Icc 0 T) u_up) :
    ∃ σ A : ℝ,
      (∀ x : V, ∀ t ∈ Set.Icc 0 T, u_low x t ∈ Set.Icc σ A) ∧
      (∀ x : V, ∀ t ∈ Set.Icc 0 T, u_up x t ∈ Set.Icc σ A) := by
  obtain ⟨a₁, b₁, h₁⟩ := exists_bounds_of_isParabolicC0 hlow
  obtain ⟨a₂, b₂, h₂⟩ := exists_bounds_of_isParabolicC0 hup
  exact ⟨min a₁ a₂, max b₁ b₂,
    fun x t ht ↦ ⟨(min_le_left a₁ a₂).trans (h₁ x t ht).1,
      (h₁ x t ht).2.trans (le_max_left b₁ b₂)⟩,
    fun x t ht ↦ ⟨(min_le_right a₁ a₂).trans (h₂ x t ht).1,
      (h₂ x t ht).2.trans (le_max_right b₁ b₂)⟩⟩

/-- Ordering theorem for upper and lower solutions of the semilinear parabolic Cauchy problem:
if $f(x, t, \cdot)$ is Lipschitz on a compact interval $[\sigma, A]$ containing the ranges of an
upper solution $\bar{u}$ and a lower solution $\underline{u}$ on $V \times [0, T]$, then
$\underline{u} \le \bar{u}$ on $V \times [0, T]$, and strictly $\underline{u} < \bar{u}$ on
$V \times (0, T]$ whenever $\bar{u}(\cdot, 0) \not\equiv \underline{u}(\cdot, 0)$. -/
theorem parabolic_cauchy_ordering
    (hG : IsWeightedGraph G ω μ) {T : ℝ} (hT : 0 < T)
    {f : V → ℝ → ℝ → ℝ} {u₀ : V → ℝ} {u_up u_up' u_low u_low' : V → ℝ → ℝ}
    (hup : IsParabolicCauchyUpperSol ω μ T f u₀ u_up u_up')
    (hlow : IsParabolicCauchyLowerSol ω μ T f u₀ u_low u_low')
    {σ A : ℝ}
    (hbnd_up : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u_up x t ∈ Set.Icc σ A)
    (hbnd_low : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u_low x t ∈ Set.Icc σ A)
    (hlip : ∃ M : ℝ, 0 < M ∧ ∀ x : V, ∀ t ∈ Set.Ioc 0 T,
      ∀ r₁ ∈ Set.Icc σ A, ∀ r₂ ∈ Set.Icc σ A, |f x t r₁ - f x t r₂| ≤ M * |r₁ - r₂|) :
    (∀ x : V, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ u_up x t) ∧
    ((∃ x : V, u_up x 0 ≠ u_low x 0) →
      ∀ x : V, ∀ t ∈ Set.Ioc 0 T, u_low x t < u_up x t) := by
  classical
  obtain ⟨M, hM, hM_lip⟩ := hlip
  let u : V → ℝ → ℝ := u_up - u_low
  let u' : V → ℝ → ℝ := u_up' - u_low'
  let cHat : V → ℝ → ℝ := fun x t ↦ if u_low x t ≤ u_up x t then M else -M
  have hu1_Icc : IsParabolicC1 Finset.univ (Set.Icc 0 T) u u' := hup.1.sub hlow.1
  have hu1 : IsParabolicC1 Finset.univ (Set.Ioc 0 T) u u' :=
    hu1_Icc.mono Finset.Subset.rfl Set.Ioc_subset_Icc_self
  have hu0 : IsParabolicC0 Finset.univ (Set.Icc 0 T) u := hu1_Icc.isParabolicC0
  have hinit : ∀ x : V, 0 ≤ u x 0 := fun x ↦
    sub_nonneg.mpr ((hlow.2.2 x).trans (hup.2.2 x))
  have hpde : ∀ x : V, ∀ t ∈ Set.Ioc 0 T,
      u' x t - laplacianV ω μ (fun y ↦ u y t) x + cHat x t * u x t ≥ 0 := by
    intro x t ht
    have htIcc : t ∈ Set.Icc 0 T := Set.Ioc_subset_Icc_self ht
    have hdiff_lap : laplacianV ω μ (fun y ↦ u y t) x =
        laplacianV ω μ (fun y ↦ u_up y t) x - laplacianV ω μ (fun y ↦ u_low y t) x :=
      laplacianV_sub (fun y ↦ u_up y t) (fun y ↦ u_low y t) x
    have hf_diff : -(M * |u_up x t - u_low x t|) ≤ f x t (u_up x t) - f x t (u_low x t) :=
      (abs_le.mp (hM_lip x t ht (u_up x t) (hbnd_up x t htIcc)
        (u_low x t) (hbnd_low x t htIcc))).1
    have hcu : cHat x t * u x t = M * |u_up x t - u_low x t| := by
      change (if u_low x t ≤ u_up x t then M else -M) * (u_up x t - u_low x t) = _
      split_ifs with hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))]; ring
    have hu_pde : f x t (u_up x t) - f x t (u_low x t) ≤
        u' x t - laplacianV ω μ (fun y ↦ u y t) x := by
      change _ ≤ (u_up' x t - u_low' x t) - laplacianV ω μ (fun y ↦ u y t) x
      rw [hdiff_lap]
      linarith [hup.2.1 x t ht, hlow.2.1 x t ht]
    linarith
  have hcHat_abs : ∀ x : V, ∀ t ∈ Set.Ioc 0 T, |cHat x t| ≤ M := fun x t _ ↦ by
    dsimp only [cHat]
    split_ifs <;> simp [abs_of_pos hM]
  have hle_all : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ u_up x t := by
    have hnn := parabolic_cauchy_weak_max_principle hG hT (k := fun x t ↦ -cHat x t) hu1 hu0
      (fun x t ht ↦ by linarith [hpde x t ht]) hinit
      ⟨M, fun x t ht ↦ by linarith [(abs_le.mp (hcHat_abs x t ht)).1]⟩
    intro x t ht
    exact sub_nonneg.mp (hnn x t ht)
  refine ⟨hle_all, fun hne x t ht ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hpos₀ : ∃ y : V, 0 < u y 0 :=
    ⟨x₀, lt_of_le_of_ne (hinit x₀) (fun h ↦ hx₀ (sub_eq_zero.mp h.symm))⟩
  have hpos := parabolic_cauchy_strong_max_principle hG hT (k := cHat) hu1 hu0 hpde hinit hpos₀
    ⟨M, hcHat_abs⟩ x t ht
  exact sub_pos.mp hpos

end Ordering

/-! ### Monotone Iterative Method for the Parabolic Cauchy Problem -/

section MonotoneMethod

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- Monotone iterative method for the semilinear parabolic Cauchy problem: given an upper
solution $\bar{u}$ and a lower solution $\underline{u}$ valued in $[\underline{\eta},
\overline{\eta}]$ on $V \times [0, T]$ with $f(x, \cdot, \cdot)$ continuous on
$[0, T] \times [\underline{\eta}, \overline{\eta}]$ and Lipschitz in the state variable on
$[\underline{\eta}, \overline{\eta}]$, there exists a unique classical solution
$u \in C^1(V \times [0, T])$ satisfying $\underline{u} \le u \le \bar{u}$ on $V \times [0, T]$. -/
theorem parabolic_cauchy_monotone_method
    (hG : IsWeightedGraph G ω μ) {T : ℝ} (hT : 0 < T)
    {f : V → ℝ → ℝ → ℝ} {u₀ : V → ℝ} {u_up u_up' u_low u_low' : V → ℝ → ℝ}
    (hup : IsParabolicCauchyUpperSol ω μ T f u₀ u_up u_up')
    (hlow : IsParabolicCauchyLowerSol ω μ T f u₀ u_low u_low')
    {η_low η_up : ℝ}
    (hbnd_up : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u_up x t ∈ Set.Icc η_low η_up)
    (hbnd_low : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u_low x t ∈ Set.Icc η_low η_up)
    (hf_cont : ∀ x : V,
      ContinuousOn (fun p : ℝ × ℝ ↦ f x p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc η_low η_up))
    (hf_lip : ∃ M : ℝ, 0 < M ∧ ∀ x : V, ∀ t ∈ Set.Ioc 0 T,
      ∀ r₁ ∈ Set.Icc η_low η_up, ∀ r₂ ∈ Set.Icc η_low η_up,
        |f x t r₁ - f x t r₂| ≤ M * |r₁ - r₂|) :
    ∃ u u' : V → ℝ → ℝ,
      IsParabolicCauchySol ω μ T f u₀ u u' ∧
      (∀ x : V, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ u x t ∧ u x t ≤ u_up x t) ∧
      ∀ v v' : V → ℝ → ℝ, IsParabolicCauchySol ω μ T f u₀ v v' →
        (∀ x : V, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ v x t ∧ v x t ≤ u_up x t) →
        ∀ x : V, ∀ t ∈ Set.Icc 0 T, v x t = u x t := by
  have hle_init : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ u_up x t :=
    (parabolic_cauchy_ordering hG hT hup hlow hbnd_up hbnd_low hf_lip).1
  obtain ⟨M, hM, hM_lip⟩ := hf_lip
  have hf_mono : ∀ x : V, ∀ t ∈ Set.Ioc 0 T,
      ∀ r₁ ∈ Set.Icc η_low η_up, ∀ r₂ ∈ Set.Icc η_low η_up,
        r₁ ≤ r₂ → f x t r₁ + M * r₁ ≤ f x t r₂ + M * r₂ := by
    intro x t ht r₁ hr₁ r₂ hr₂ hr₁₂
    have hlip := (abs_le.mp (hM_lip x t ht r₂ hr₂ r₁ hr₁)).1
    rw [abs_of_nonneg (sub_nonneg.mpr hr₁₂)] at hlip
    linarith
  let H : (V → ℝ → ℝ) → V → ℝ → ℝ := fun v x t ↦ f x t (v x t) + M * v x t
  let F : (V → ℝ → ℝ) → V → ℝ → ℝ := fun v ↦ linearParabolicCauchySol ω μ M u₀ (H v)
  let F' : (V → ℝ → ℝ) → V → ℝ → ℝ := fun v ↦ linearParabolicCauchySolDeriv ω μ M u₀ (H v)
  let InInterval : (V → ℝ → ℝ) → Prop := fun v ↦
    IsParabolicC0 Finset.univ (Set.Icc 0 T) v ∧
      ∀ x : V, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ v x t ∧ v x t ≤ u_up x t
  have hmem_η : ∀ {v : V → ℝ → ℝ}, InInterval v →
      ∀ x : V, ∀ t ∈ Set.Icc 0 T, v x t ∈ Set.Icc η_low η_up := fun hv x t ht ↦
    ⟨(hbnd_low x t ht).1.trans (hv.2 x t ht).1, (hv.2 x t ht).2.trans (hbnd_up x t ht).2⟩
  have hH_C0 : ∀ {v : V → ℝ → ℝ}, InInterval v → IsParabolicC0 Finset.univ (Set.Icc 0 T) (H v) :=
    fun hv x hx ↦ (continuousOn_comp_f hf_cont hv.1 (hmem_η hv) x).add
      (continuousOn_const.mul (hv.1 x hx))
  have hF_C1 : ∀ {v : V → ℝ → ℝ}, InInterval v →
      IsParabolicC1 Finset.univ (Set.Icc 0 T) (F v) (F' v) :=
    fun hv ↦ linearParabolicCauchySol_isParabolicC1_Icc hT M u₀ (hH_C0 hv)
  have hF_mono : ∀ {v w : V → ℝ → ℝ}, InInterval v → InInterval w →
      (∀ x : V, ∀ t ∈ Set.Icc 0 T, v x t ≤ w x t) →
      ∀ x : V, ∀ t ∈ Set.Icc 0 T, F v x t ≤ F w x t := by
    intro v w hv hw hvw
    exact parabolic_cauchy_weak_max_principle_le hG hT (k := fun _ _ ↦ -M)
      ((hF_C1 hv).mono Finset.Subset.rfl Set.Ioc_subset_Icc_self)
      ((hF_C1 hw).mono Finset.Subset.rfl Set.Ioc_subset_Icc_self)
      (hF_C1 hv).isParabolicC0 (hF_C1 hw).isParabolicC0
      (fun x t ht ↦ by
        have htIcc := Set.Ioc_subset_Icc_self ht
        have hpv := linearParabolicCauchySol_pde hG M u₀ (H v) x t
        have hpw := linearParabolicCauchySol_pde hG M u₀ (H w) x t
        have hHle : H v x t ≤ H w x t :=
          hf_mono x t ht (v x t) (hmem_η hv x t htIcc) (w x t) (hmem_η hw x t htIcc)
            (hvw x t htIcc)
        linarith)
      (fun x ↦ by
        dsimp only [F]
        rw [linearParabolicCauchySol_initial hG M u₀ (H v) x,
          linearParabolicCauchySol_initial hG M u₀ (H w) x])
      ⟨-M, fun _ _ _ ↦ le_rfl⟩
  have hlow_in : InInterval u_low :=
    ⟨hlow.1.isParabolicC0, fun x t ht ↦ ⟨le_rfl, hle_init x t ht⟩⟩
  have hup_in : InInterval u_up :=
    ⟨hup.1.isParabolicC0, fun x t ht ↦ ⟨hle_init x t ht, le_rfl⟩⟩
  have hlow_step : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ F u_low x t :=
    parabolic_cauchy_weak_max_principle_le hG hT (k := fun _ _ ↦ -M)
      (hlow.1.mono Finset.Subset.rfl Set.Ioc_subset_Icc_self)
      ((hF_C1 hlow_in).mono Finset.Subset.rfl Set.Ioc_subset_Icc_self)
      hlow.1.isParabolicC0 (hF_C1 hlow_in).isParabolicC0
      (fun x t ht ↦ by
        have hp := linearParabolicCauchySol_pde hG M u₀ (H u_low) x t
        dsimp only [F, F', H] at hp ⊢
        linarith [hlow.2.1 x t ht])
      (fun x ↦ by
        dsimp only [F]
        rw [linearParabolicCauchySol_initial hG M u₀ (H u_low) x]
        exact hlow.2.2 x)
      ⟨-M, fun _ _ _ ↦ le_rfl⟩
  have hup_step : ∀ x : V, ∀ t ∈ Set.Icc 0 T, F u_up x t ≤ u_up x t :=
    parabolic_cauchy_weak_max_principle_le hG hT (k := fun _ _ ↦ -M)
      ((hF_C1 hup_in).mono Finset.Subset.rfl Set.Ioc_subset_Icc_self)
      (hup.1.mono Finset.Subset.rfl Set.Ioc_subset_Icc_self)
      (hF_C1 hup_in).isParabolicC0 hup.1.isParabolicC0
      (fun x t ht ↦ by
        have hp := linearParabolicCauchySol_pde hG M u₀ (H u_up) x t
        dsimp only [F, F', H] at hp ⊢
        linarith [hup.2.1 x t ht])
      (fun x ↦ by
        dsimp only [F]
        rw [linearParabolicCauchySol_initial hG M u₀ (H u_up) x]
        exact hup.2.2 x)
      ⟨-M, fun _ _ _ ↦ le_rfl⟩
  let lowSeq : ℕ → V → ℝ → ℝ := fun k ↦ F^[k] u_low
  let upSeq : ℕ → V → ℝ → ℝ := fun k ↦ F^[k] u_up
  have hchain : ∀ k : ℕ, InInterval (lowSeq k) ∧ InInterval (upSeq k) ∧
      (∀ x : V, ∀ t ∈ Set.Icc 0 T, lowSeq k x t ≤ lowSeq (k + 1) x t) ∧
      (∀ x : V, ∀ t ∈ Set.Icc 0 T, upSeq (k + 1) x t ≤ upSeq k x t) ∧
      (∀ x : V, ∀ t ∈ Set.Icc 0 T, lowSeq k x t ≤ upSeq k x t) := by
    intro k
    induction k with
    | zero => exact ⟨hlow_in, hup_in, hlow_step, hup_step, hle_init⟩
    | succ k ih =>
      obtain ⟨hlk, huk, hl_inc, hu_dec, hlu⟩ := ih
      have hlu_next : ∀ x : V, ∀ t ∈ Set.Icc 0 T, lowSeq (k + 1) x t ≤ upSeq (k + 1) x t := by
        simpa [lowSeq, upSeq, Function.iterate_succ_apply'] using hF_mono hlk huk hlu
      have hlk_next : InInterval (lowSeq (k + 1)) := by
        refine ⟨?_, fun x t ht ↦ ⟨(hlk.2 x t ht).1.trans (hl_inc x t ht),
          (hlu_next x t ht).trans ((hu_dec x t ht).trans (huk.2 x t ht).2)⟩⟩
        simpa [lowSeq, Function.iterate_succ_apply'] using (hF_C1 hlk).isParabolicC0
      have huk_next : InInterval (upSeq (k + 1)) := by
        refine ⟨?_, fun x t ht ↦ ⟨((hlk.2 x t ht).1.trans (hl_inc x t ht)).trans
          (hlu_next x t ht), (hu_dec x t ht).trans (huk.2 x t ht).2⟩⟩
        simpa [upSeq, Function.iterate_succ_apply'] using (hF_C1 huk).isParabolicC0
      refine ⟨hlk_next, huk_next, ?_, ?_, hlu_next⟩
      · simpa [lowSeq, Function.iterate_succ_apply'] using hF_mono hlk hlk_next hl_inc
      · simpa [upSeq, Function.iterate_succ_apply'] using hF_mono huk_next huk hu_dec
  let u : V → ℝ → ℝ := fun x t ↦ ⨅ k : ℕ, upSeq k x t
  let g : V → ℝ → ℝ := fun x t ↦ laplacianV ω μ (fun y ↦ u y t) x + f x t (u x t)
  have hu_tend : ∀ x : V, ∀ t ∈ Set.Icc 0 T,
      Filter.Tendsto (fun k ↦ upSeq k x t) Filter.atTop (𝓝 (u x t)) := fun x t ht ↦
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ (hchain k).2.2.2.1 x t ht)
      ⟨u_low x t, by rintro _ ⟨k, rfl⟩; exact ((hchain k).2.1.2 x t ht).1⟩
  have hu_bounds : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u_low x t ≤ u x t ∧ u x t ≤ u_up x t :=
    fun x t ht ↦
      ⟨ge_of_tendsto (hu_tend x t ht)
          (Filter.Eventually.of_forall fun k ↦ ((hchain k).2.1.2 x t ht).1),
        le_of_tendsto (hu_tend x t ht)
          (Filter.Eventually.of_forall fun k ↦ ((hchain k).2.1.2 x t ht).2)⟩
  have hu_mem_η : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u x t ∈ Set.Icc η_low η_up := fun x t ht ↦
    ⟨(hbnd_low x t ht).1.trans (hu_bounds x t ht).1,
      (hu_bounds x t ht).2.trans (hbnd_up x t ht).2⟩
  have hu_zero : ∀ x : V, u x 0 = u₀ x := fun x ↦ by
    have ht1 : Filter.Tendsto (fun k ↦ upSeq (k + 1) x 0) Filter.atTop (𝓝 (u x 0)) :=
      (hu_tend x 0 ⟨le_rfl, hT.le⟩).comp (Filter.tendsto_add_atTop_nat 1)
    have hconst : (fun k ↦ upSeq (k + 1) x 0) = fun _ ↦ u₀ x := funext fun k ↦ by
      simp only [upSeq, Function.iterate_succ_apply']
      exact linearParabolicCauchySol_initial hG M u₀ (H (upSeq k)) x
    rw [hconst] at ht1
    exact tendsto_nhds_unique ht1 tendsto_const_nhds
  have hR_bnd : ∀ k : ℕ, ∀ y : V, ∀ s ∈ Set.Icc 0 T, |upSeq k y s| ≤ max |η_low| |η_up| := by
    intro k y s hs
    have hmem := hmem_η (hchain k).2.1 y s hs
    exact abs_le.mpr ⟨by linarith [hmem.1, neg_abs_le η_low, le_max_left |η_low| |η_up|],
      hmem.2.trans ((le_abs_self η_up).trans (le_max_right |η_low| |η_up|))⟩
  have hup_succ : ∀ k : ℕ, upSeq (k + 1) = F (upSeq k) := fun k ↦
    Function.iterate_succ_apply' F k u_up
  have hg_tend : ∀ x : V, ∀ s ∈ Set.Icc 0 T,
      Filter.Tendsto (fun k ↦ F' (upSeq k) x s) Filter.atTop (𝓝 (g x s)) := by
    intro x s hs
    have heq_k : ∀ k : ℕ, F' (upSeq k) x s =
        laplacianV ω μ (fun y ↦ upSeq (k + 1) y s) x - M * upSeq (k + 1) x s +
          f x s (upSeq k x s) + M * upSeq k x s := fun k ↦ by
      have hp := linearParabolicCauchySol_pde hG M u₀ (H (upSeq k)) x s
      rw [hup_succ k]
      dsimp only [F, F', H] at hp ⊢
      linarith
    simp_rw [heq_k]
    have hlap : Filter.Tendsto (fun k ↦ laplacianV ω μ (fun y ↦ upSeq (k + 1) y s) x)
        Filter.atTop (𝓝 (laplacianV ω μ (fun y ↦ u y s) x)) := by
      simp only [laplacianV_def]
      exact tendsto_finsetSum _ fun y _ ↦
        (((hu_tend y s hs).comp (Filter.tendsto_add_atTop_nat 1)).sub
          ((hu_tend x s hs).comp (Filter.tendsto_add_atTop_nat 1))).mul_const (ω y x / μ x)
    have hf_t : Filter.Tendsto (fun k ↦ f x s (upSeq k x s)) Filter.atTop
        (𝓝 (f x s (u x s))) := by
      have hpair : Filter.Tendsto (fun k ↦ (s, upSeq k x s)) Filter.atTop
          (𝓝[Set.Icc 0 T ×ˢ Set.Icc η_low η_up] (s, u x s)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.prodMk_nhds (hu_tend x s hs))
          (Filter.Eventually.of_forall fun k ↦ ⟨hs, hmem_η (hchain k).2.1 x s hs⟩)
      exact ((hf_cont x) (s, u x s) ⟨hs, hu_mem_η x s hs⟩).tendsto.comp hpair
    have hM1 := ((hu_tend x s hs).comp (Filter.tendsto_add_atTop_nat 1)).const_mul M
    have hM2 := (hu_tend x s hs).const_mul M
    have hlim : laplacianV ω μ (fun y ↦ u y s) x - M * u x s + f x s (u x s) + M * u x s =
        g x s := by dsimp only [g]; ring
    exact hlim ▸ ((hlap.sub hM1).add hf_t).add hM2
  have hg_uniform_bnd : ∀ x : V, ∃ B : ℝ, ∀ k : ℕ, ∀ s ∈ Set.Icc 0 T,
      ‖F' (upSeq k) x s‖ ≤ B := by
    intro x
    obtain ⟨F_bnd, hF_bnd⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hf_cont x)
    let R := max |η_low| |η_up|
    let L_bnd := ∑ y : V, (R + R) * |ω y x / μ x|
    refine ⟨L_bnd + 2 * M * R + F_bnd, fun k s hs ↦ ?_⟩
    have hp := linearParabolicCauchySol_pde hG M u₀ (H (upSeq k)) x s
    have hFk : F' (upSeq k) x s =
        laplacianV ω μ (fun y ↦ upSeq (k + 1) y s) x +
          M * (upSeq k x s - upSeq (k + 1) x s) + f x s (upSeq k x s) := by
      rw [hup_succ k]
      dsimp only [F, F', H] at hp ⊢
      linarith
    have hlap_b : |laplacianV ω μ (fun y ↦ upSeq (k + 1) y s) x| ≤ L_bnd := by
      rw [laplacianV_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (abs_sub _ _).trans (add_le_add (hR_bnd (k + 1) y s hs) (hR_bnd (k + 1) x s hs))
    have hM_b : |M * (upSeq k x s - upSeq (k + 1) x s)| ≤ 2 * M * R := by
      rw [abs_mul, abs_of_pos hM]
      have hsub := (abs_sub _ _).trans (add_le_add (hR_bnd k x s hs) (hR_bnd (k + 1) x s hs))
      nlinarith
    have hf_b : |f x s (upSeq k x s)| ≤ F_bnd :=
      hF_bnd (s, upSeq k x s) ⟨hs, hmem_η (hchain k).2.1 x s hs⟩
    rw [Real.norm_eq_abs, hFk]
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hlap_b hM_b)) hf_b)
  have hu_int_eq : ∀ x : V, ∀ t ∈ Set.Icc 0 T, u x t = u₀ x + ∫ s in (0 : ℝ)..t, g x s := by
    intro x t ht
    obtain ⟨B, hB⟩ := hg_uniform_bnd x
    have hsub : Set.uIoc 0 t ⊆ Set.Icc 0 T := by
      rw [Set.uIoc_of_le ht.1]
      exact Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)
    have hdom : Filter.Tendsto (fun k ↦ ∫ s in (0 : ℝ)..t, F' (upSeq k) x s)
        Filter.atTop (𝓝 (∫ s in (0 : ℝ)..t, g x s)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
        (Filter.Eventually.of_forall fun k ↦
          (((hF_C1 (hchain k).2.1).continuousOn_deriv (Finset.mem_univ x)).mono
            hsub).aestronglyMeasurable measurableSet_uIoc)
        (Filter.Eventually.of_forall fun k ↦
          Filter.Eventually.of_forall fun s hs ↦ hB k s (hsub hs))
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun s hs ↦ hg_tend x s (hsub hs))
    have hlhs : Filter.Tendsto (fun k ↦ ∫ s in (0 : ℝ)..t, F' (upSeq k) x s)
        Filter.atTop (𝓝 (u x t - u₀ x)) := by
      have heq : (fun k ↦ ∫ s in (0 : ℝ)..t, F' (upSeq k) x s) =
          fun k ↦ upSeq (k + 1) x t - u₀ x := funext fun k ↦ by
        have hftc := integral_eq_sub_of_isParabolicC1 (hF_C1 (hchain k).2.1) x ht
        have h0 := linearParabolicCauchySol_initial hG M u₀ (H (upSeq k)) x
        simpa [upSeq, Function.iterate_succ_apply', F, F', h0] using hftc
      rw [heq]
      exact ((hu_tend x t ht).comp (Filter.tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
    linarith [tendsto_nhds_unique hlhs hdom]
  have hu_C0 : IsParabolicC0 Finset.univ (Set.Icc 0 T) u := by
    intro x _
    obtain ⟨B, hB⟩ := hg_uniform_bnd x
    have hg_meas : AEStronglyMeasurable (g x) (volume.restrict (Set.Ioc 0 T)) :=
      aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun k ↦ (((hF_C1 (hchain k).2.1).continuousOn_deriv (Finset.mem_univ x)).mono
          Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          hg_tend x s (Set.Ioc_subset_Icc_self hs))
    have hg_int : IntegrableOn (g x) (Set.Ioc 0 T) volume :=
      (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)).mono' hg_meas
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
          le_of_tendsto (hg_tend x s (Set.Ioc_subset_Icc_self hs)).norm
            (Filter.Eventually.of_forall fun k ↦ hB k s (Set.Ioc_subset_Icc_self hs)))
    have hg_iint : IntervalIntegrable (g x) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hg_int
    have hprim : ContinuousOn (fun t ↦ u₀ x + ∫ s in (0 : ℝ)..t, g x s) (Set.Icc 0 T) :=
      continuousOn_const.add (Set.uIcc_of_le hT.le ▸
        intervalIntegral.continuousOn_primitive_interval' hg_iint Set.left_mem_uIcc)
    exact hprim.congr fun t ht ↦ hu_int_eq x t ht
  have hg_C0 : IsParabolicC0 Finset.univ (Set.Icc 0 T) g := fun x _ ↦
    (continuousOn_laplacianV hu_C0 x).add (continuousOn_comp_f hf_cont hu_C0 hu_mem_η x)
  have hu_C1 : IsParabolicC1 Finset.univ (Set.Icc 0 T) u g := by
    refine ⟨fun x _ t ht ↦ ?_, hg_C0⟩
    have : Fact (t ∈ Set.Icc 0 T) := ⟨ht⟩
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc_right ht.2
    have hderiv_prim : HasDerivWithinAt (fun τ ↦ u₀ x + ∫ s in (0 : ℝ)..τ, g x s)
        (g x t) (Set.Icc 0 T) t := by
      have hg_cont_x := hg_C0 x (Finset.mem_univ x)
      exact (intervalIntegral.integral_hasDerivWithinAt_right
        (((Set.uIcc_of_le hT.le ▸ hg_cont_x).intervalIntegrable).mono_set hsub)
        (hg_cont_x.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        (hg_cont_x t ht)).const_add (u₀ x)
    exact hderiv_prim.congr (fun τ hτ ↦ hu_int_eq x τ hτ) (hu_int_eq x t ht)
  have hu_sol : IsParabolicCauchySol ω μ T f u₀ u g :=
    ⟨hu_C1, fun x t _ ↦ by dsimp only [g]; ring, hu_zero⟩
  refine ⟨u, g, hu_sol, hu_bounds, fun v v' hv_sol hv_bnds x t ht ↦ ?_⟩
  have hv_mem_η : ∀ y : V, ∀ s ∈ Set.Icc 0 T, v y s ∈ Set.Icc η_low η_up := fun y s hs ↦
    ⟨(hbnd_low y s hs).1.trans (hv_bnds y s hs).1, (hv_bnds y s hs).2.trans (hbnd_up y s hs).2⟩
  have hvu := (parabolic_cauchy_ordering hG hT hu_sol.isUpperSol hv_sol.isLowerSol
    hu_mem_η hv_mem_η ⟨M, hM, hM_lip⟩).1 x t ht
  have huv := (parabolic_cauchy_ordering hG hT hv_sol.isUpperSol hu_sol.isLowerSol
    hv_mem_η hu_mem_η ⟨M, hM, hM_lip⟩).1 x t ht
  exact le_antisymm hvu huv

end MonotoneMethod

/-! ### Global $[0, \infty)$ Gluing Corollary -/

section GlobalGluing

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}

/-- Global $[0, \infty)$ existence and uniqueness for the semilinear parabolic Cauchy problem:
if global upper and lower solutions $\bar{u}, \underline{u}$ remain inside a compact range
$[\underline{\eta}, \overline{\eta}]$ on $V \times [0, \infty)$ where $f$ is continuous and
locally Lipschitz in the state variable on each finite horizon $(0, T]$, then gluing the unique
finite-horizon solutions produces a unique global solution $u \in C^1(V \times [0, \infty))$
satisfying $\underline{u} \le u \le \bar{u}$ on $V \times [0, \infty)$. -/
theorem parabolic_cauchy_global_exists_unique_of_bounds
    (hG : IsWeightedGraph G ω μ)
    {f : V → ℝ → ℝ → ℝ} {u₀ : V → ℝ} {u_up u_up' u_low u_low' : V → ℝ → ℝ}
    {η_low η_up : ℝ}
    (hup : IsGlobalParabolicCauchyUpperSol ω μ f u₀ u_up u_up')
    (hlow : IsGlobalParabolicCauchyLowerSol ω μ f u₀ u_low u_low')
    (hbnd_up : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u_up x t ∈ Set.Icc η_low η_up)
    (hbnd_low : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u_low x t ∈ Set.Icc η_low η_up)
    (hf_cont : ∀ x : V,
      ContinuousOn (fun p : ℝ × ℝ ↦ f x p.1 p.2) (Set.Ici 0 ×ˢ Set.Icc η_low η_up))
    (hf_lip : ∀ T : ℝ, 0 < T → ∃ M : ℝ, 0 < M ∧ ∀ x : V, ∀ t ∈ Set.Ioc 0 T,
      ∀ r₁ ∈ Set.Icc η_low η_up, ∀ r₂ ∈ Set.Icc η_low η_up,
        |f x t r₁ - f x t r₂| ≤ M * |r₁ - r₂|) :
    ∃ u u' : V → ℝ → ℝ,
      IsGlobalParabolicCauchySol ω μ f u₀ u u' ∧
      (∀ x : V, ∀ t : ℝ, 0 ≤ t → u_low x t ≤ u x t ∧ u x t ≤ u_up x t) ∧
      ∀ v v' : V → ℝ → ℝ, IsGlobalParabolicCauchySol ω μ f u₀ v v' →
        (∀ x : V, ∀ t : ℝ, 0 ≤ t → u_low x t ≤ v x t ∧ v x t ≤ u_up x t) →
        ∀ x : V, ∀ t : ℝ, 0 ≤ t → v x t = u x t := by
  have hfin : ∀ n : ℕ, ∃ u_n u'_n : V → ℝ → ℝ,
      IsParabolicCauchySol ω μ ((n : ℝ) + 1) f u₀ u_n u'_n ∧
      (∀ x : V, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), u_low x t ≤ u_n x t ∧ u_n x t ≤ u_up x t) ∧
      ∀ v v' : V → ℝ → ℝ, IsParabolicCauchySol ω μ ((n : ℝ) + 1) f u₀ v v' →
        (∀ x : V, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), u_low x t ≤ v x t ∧ v x t ≤ u_up x t) →
        ∀ x : V, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), v x t = u_n x t := fun n ↦
    parabolic_cauchy_monotone_method hG (T := (n : ℝ) + 1) (by positivity)
      (hup.toFinite ((n : ℝ) + 1)) (hlow.toFinite ((n : ℝ) + 1))
      (fun x t ht ↦ hbnd_up x t ht.1) (fun x t ht ↦ hbnd_low x t ht.1)
      (fun x ↦ (hf_cont x).mono (Set.prod_mono Set.Icc_subset_Ici_self Set.Subset.rfl))
      (hf_lip ((n : ℝ) + 1) (by positivity))
  let u_seq : ℕ → V → ℝ → ℝ := fun n ↦ (hfin n).choose
  let u'_seq : ℕ → V → ℝ → ℝ := fun n ↦ (hfin n).choose_spec.choose
  have hu_sol : ∀ n : ℕ, IsParabolicCauchySol ω μ ((n : ℝ) + 1) f u₀ (u_seq n) (u'_seq n) :=
    fun n ↦ (hfin n).choose_spec.choose_spec.1
  have hu_bnds : ∀ n : ℕ, ∀ x : V, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1),
      u_low x t ≤ u_seq n x t ∧ u_seq n x t ≤ u_up x t :=
    fun n ↦ (hfin n).choose_spec.choose_spec.2.1
  have hu_uniq : ∀ n : ℕ, ∀ v v' : V → ℝ → ℝ,
      IsParabolicCauchySol ω μ ((n : ℝ) + 1) f u₀ v v' →
      (∀ x : V, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), u_low x t ≤ v x t ∧ v x t ≤ u_up x t) →
      ∀ x : V, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), v x t = u_seq n x t :=
    fun n ↦ (hfin n).choose_spec.choose_spec.2.2
  have hagree_le : ∀ {m n : ℕ}, m ≤ n → ∀ x : V, ∀ t ∈ Set.Icc 0 ((m : ℝ) + 1),
      u_seq n x t = u_seq m x t := fun {m n} hmn ↦
    hu_uniq m (u_seq n) (u'_seq n)
      (isParabolicCauchySol_mono (by exact_mod_cast Nat.add_le_add_right hmn 1) (hu_sol n))
      (fun x t ht ↦ hu_bnds n x t
        ⟨ht.1, ht.2.trans (by exact_mod_cast Nat.add_le_add_right hmn 1)⟩)
  have hagree : ∀ m n : ℕ, ∀ x : V, ∀ t : ℝ,
      t ∈ Set.Icc 0 ((m : ℝ) + 1) → t ∈ Set.Icc 0 ((n : ℝ) + 1) →
      u_seq m x t = u_seq n x t := fun m n x t htm htn ↦ by
    rcases le_total m n with hmn | hnm
    · exact (hagree_le hmn x t htm).symm
    · exact hagree_le hnm x t htn
  let u : V → ℝ → ℝ := fun x t ↦ u_seq ⌊max t 0⌋₊ x t
  let u' : V → ℝ → ℝ := fun x t ↦ laplacianV ω μ (fun y ↦ u y t) x + f x t (u x t)
  have hu_eq_seq : ∀ n : ℕ, ∀ x : V, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), u x t = u_seq n x t := by
    intro n x t ht
    have hlt : t < (⌊max t 0⌋₊ : ℝ) + 1 := by
      rw [max_eq_left ht.1]; exact Nat.lt_floor_add_one t
    exact hagree ⌊max t 0⌋₊ n x t ⟨ht.1, hlt.le⟩ ht
  have hu_global_bnds : ∀ x : V, ∀ t : ℝ, 0 ≤ t → u_low x t ≤ u x t ∧ u x t ≤ u_up x t := by
    intro x t ht
    have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
    rw [hu_eq_seq ⌊t⌋₊ x t ⟨ht, hlt.le⟩]
    exact hu_bnds ⌊t⌋₊ x t ⟨ht, hlt.le⟩
  have hu_mem_η : ∀ x : V, ∀ t ∈ Set.Ici (0 : ℝ), u x t ∈ Set.Icc η_low η_up := fun x t ht ↦
    ⟨(hbnd_low x t ht).1.trans (hu_global_bnds x t ht).1,
      (hu_global_bnds x t ht).2.trans (hbnd_up x t ht).2⟩
  have hu_deriv : ∀ x : V, ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (u x) (u' x t) (Set.Ici 0) t := by
    intro x t ht
    let n : ℕ := ⌊t⌋₊
    have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
    have ht_Icc : t ∈ Set.Icc 0 ((n : ℝ) + 1) := ⟨ht, ht_lt.le⟩
    have hu'_eq : u'_seq n x t = u' x t := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · have h0 := parabolicCauchySol_deriv_eq_at_zero (T := (n : ℝ) + 1) (by positivity)
          (hu_sol n)
          (fun y s hs ↦ ⟨(hbnd_low y s hs.1).1.trans (hu_bnds n y s hs).1,
            (hu_bnds n y s hs).2.trans (hbnd_up y s hs.1).2⟩)
          (fun y ↦ (hf_cont y).mono (Set.prod_mono Set.Icc_subset_Ici_self Set.Subset.rfl)) x
        rw [h0]
        dsimp only [u']
        rw [hu_eq_seq n x 0 ht_Icc,
          show (fun y ↦ u y 0) = fun y ↦ u_seq n y 0 from
            funext fun y ↦ hu_eq_seq n y 0 ht_Icc]
      · have hp := (hu_sol n).2.1 x t ⟨ht_pos, ht_lt.le⟩
        dsimp only [u']
        rw [hu_eq_seq n x t ht_Icc,
          show (fun y ↦ u y t) = fun y ↦ u_seq n y t from
            funext fun y ↦ hu_eq_seq n y t ht_Icc]
        linarith
    have hd_Icc : HasDerivWithinAt (u x) (u' x t) (Set.Icc 0 ((n : ℝ) + 1)) t := by
      rw [← hu'_eq]
      exact ((hu_sol n).1.hasDerivWithinAt (Finset.mem_univ x) ht_Icc).congr
        (fun s hs ↦ hu_eq_seq n x s hs) (hu_eq_seq n x t ht_Icc)
    have hmem : Set.Icc 0 ((n : ℝ) + 1) ∈ 𝓝[Set.Ici 0] t := by
      have hIio : Set.Iio ((n : ℝ) + 1) ∈ 𝓝[Set.Ici 0] t :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht_lt)
      exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hIio)
        fun s hs ↦ ⟨hs.1, hs.2.le⟩
    exact hd_Icc.mono_of_mem_nhdsWithin hmem
  have hu_C0 : IsParabolicC0 Finset.univ (Set.Ici 0) u := fun x _ t ht ↦
    (hu_deriv x t ht).continuousWithinAt
  have hu'_C0 : IsParabolicC0 Finset.univ (Set.Ici 0) u' := fun x _ ↦
    (continuousOn_laplacianV hu_C0 x).add (continuousOn_comp_f hf_cont hu_C0 hu_mem_η x)
  have hu_global_sol : IsGlobalParabolicCauchySol ω μ f u₀ u u' :=
    ⟨⟨fun x _ t ht ↦ hu_deriv x t ht, hu'_C0⟩,
      fun x t _ ↦ by dsimp only [u']; ring,
      fun x ↦ by
        rw [hu_eq_seq 0 x 0 ⟨le_rfl, by norm_num⟩]
        exact (hu_sol 0).2.2 x⟩
  refine ⟨u, u', hu_global_sol, hu_global_bnds, fun v v' hv_sol hv_bnds x t ht ↦ ?_⟩
  let n : ℕ := ⌊t⌋₊
  have ht_Icc : t ∈ Set.Icc 0 ((n : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
  rw [hu_eq_seq n x t ht_Icc]
  exact hu_uniq n v v' (hv_sol.toFinite ((n : ℝ) + 1)) (fun y s hs ↦ hv_bnds y s hs.1) x t ht_Icc

end GlobalGluing

end Papers.arxiv_2208_06637
