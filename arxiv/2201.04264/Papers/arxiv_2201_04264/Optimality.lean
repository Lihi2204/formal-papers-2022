module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Min Jiang, Rui Shen, Zhiqing Meng, Chuangyin Dang, "Optimization Condition and Algorithm of
Optimization with Convertible Nonconvex Function", arXiv:2201.04264 (staged source, 2022-01-11),
https://arxiv.org/abs/2201.04264. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import «Papers».arxiv_2201_04264.Defs

import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.Differentiability

/-!
# Global Optimality Conditions for Unconstrained Convertible Nonconvex Optimization

First-order linearized-program and Karush–Kuhn–Tucker global optimality conditions for
unconstrained convertible nonconvex optimization `(UOP)` via its lifted convex-constrained
representation `(CNP)` on real Hilbert product spaces `WithLp 2 (E × F)`.

## Main declarations

- **Direction and descent cones**: `ConvertibleForm.linDirectionCone`,
  `ConvertibleForm.linEqualityDirectionCone`, `ConvertibleForm.descentCone`,
  `ConvertibleForm.linEqualityDirectionCone_subset_linDirectionCone`,
  `ConvertibleForm.feasibleSet_subset_add_linDirectionCone`,
  `ConvertibleForm.exactSet_subset_add_linDirectionCone`.
- **Linearized-program and KKT predicates**: `ConvertibleForm.IsLinProgramOptimal`,
  `ConvertibleForm.IsCNPZeroOptimal`, `ConvertibleForm.IsKKTMultipliers`.
- **Global optimality and duality theorems**:
  `ConvertibleForm.isMinOn_and_exists_kkt_of_isLinProgramOptimal`,
  `ConvertibleForm.isMinOn_of_isMinOn_cnpp`,
  `ConvertibleForm.exists_mem_exactSet_inner_gradient_lt_zero_of_not_isMinOn`,
  `ConvertibleForm.isMinOn_of_nonneg_kkt`, `ConvertibleForm.isMinOn_of_gradient_eq_zero`,
  `ConvertibleForm.isMinOn_of_disjoint_descentCone`,
  `ConvertibleForm.isMinOn_diff_linEqualityDirectionCone_of_disjoint`,
  `ConvertibleForm.isMinOn_and_exists_kkt_of_isCNPZeroOptimal`,
  `ConvertibleForm.isMinOn_of_kkt_of_linEquality_or_disjoint`,
  `ConvertibleForm.exists_isCNPZeroOptimal_iff_exists_isKKTMultipliers`.
- **Counterexample and worked example**: `exists_isCNPZeroOptimal_not_isMinOn`, `ex5Fun`,
  `ex5Form`, `ex5Form_isExact`, `ex5Form_isDifferentiable`, `ex5Fun_not_convexOn`,
  `ex5_global_min_and_kkt`.

## Source correspondence

Anchored to Section 3 of `CNP2_arXiv.tex` (`arXiv:2201.04264v1`,
lines 353–620):

- `(CNP)(x, y)`, `(CNP0)(x, y)`, `T(x, y)` (`\eqref{eq:d9}`), `T_0(x, y)` (`\eqref{eq:d10}`),
  and `K_g(x*, y*)` correspond to `linDirectionCone`, `linEqualityDirectionCone`, `descentCone`,
  `IsLinProgramOptimal`, and `IsCNPZeroOptimal`.
- Inclusion `X(g) ⊆ T(x*, y*) + (x*, y*)` (line 506) corresponds to
  `feasibleSet_subset_add_linDirectionCone` and `exactSet_subset_add_linDirectionCone`.
- Theorem 1 (`\eqref{eq:d4}`–`\eqref{eq:d5}`, lines 395–402):
  `isMinOn_and_exists_kkt_of_isLinProgramOptimal`.
- Corollary 2 (lines 436–446): `isMinOn_of_isMinOn_cnpp` and
  `exists_mem_exactSet_inner_gradient_lt_zero_of_not_isMinOn`.
- Theorem 2 (lines 450–454): `isMinOn_of_nonneg_kkt`.
- Theorem 3 (lines 475–478): `isMinOn_of_gradient_eq_zero`.
- Lemma 1 (`\eqref{eq:d11}`, lines 516–522): `isMinOn_of_disjoint_descentCone`.
- Lemma 2 (`\eqref{eq:d12}`, lines 529–535): `isMinOn_diff_linEqualityDirectionCone_of_disjoint`.
- Theorem 4 (`\eqref{eq:d12}`–`\eqref{eq:d15}`, lines 540–551):
  `isMinOn_and_exists_kkt_of_isCNPZeroOptimal`.
- Theorem 5 (lines 573–576): `isMinOn_of_kkt_of_linEquality_or_disjoint`.
- Theorem 6 (lines 582–586): `exists_isCNPZeroOptimal_iff_exists_isKKTMultipliers`.
- Remark on non-sufficiency without `\eqref{eq:d12}`/`\eqref{eq:d13}` (line 588):
  `exists_isCNPZeroOptimal_not_isMinOn`.
- Example 5 (lines 591–615): `ex5Fun`, `ex5Form`, `ex5Form_isExact`,
  `ex5Form_isDifferentiable`, `ex5Fun_not_convexOn`, `ex5_global_min_and_kkt`.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace BigOperators

namespace Papers.arxiv_2201_04264

namespace ConvertibleForm

section Definitions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {s r : ℕ}
  (form : ConvertibleForm E F s r)

/-- Linearized feasible direction set at `z`: directions `d` satisfying
`form.gIneq i z + ⟪gradient (form.gIneq i) z, d⟫ ≤ 0` for all `i` and
`⟪gradient (form.hEq j) z, d⟫ ≤ 0` for all `j`. -/
def linDirectionCone (z : WithLp 2 (E × F)) : Set (WithLp 2 (E × F)) :=
  {d | (∀ i, form.gIneq i z + ⟪gradient (form.gIneq i) z, d⟫ ≤ 0) ∧
    (∀ j, ⟪gradient (form.hEq j) z, d⟫ ≤ 0)}

theorem linDirectionCone_def (z : WithLp 2 (E × F)) :
    form.linDirectionCone z =
      {d | (∀ i, form.gIneq i z + ⟪gradient (form.gIneq i) z, d⟫ ≤ 0) ∧
        (∀ j, ⟪gradient (form.hEq j) z, d⟫ ≤ 0)} := rfl

@[simp, grind =] theorem mem_linDirectionCone_iff {z d : WithLp 2 (E × F)} :
    d ∈ form.linDirectionCone z ↔
      (∀ i, form.gIneq i z + ⟪gradient (form.gIneq i) z, d⟫ ≤ 0) ∧
        (∀ j, ⟪gradient (form.hEq j) z, d⟫ ≤ 0) := Iff.rfl

/-- Linearized equality-preserving direction set at `z`: directions `d` satisfying
`form.gIneq i z + ⟪gradient (form.gIneq i) z, d⟫ ≤ 0` for all `i` and
`⟪gradient (form.hEq j) z, d⟫ = 0` for all `j`. -/
def linEqualityDirectionCone (z : WithLp 2 (E × F)) : Set (WithLp 2 (E × F)) :=
  {d | (∀ i, form.gIneq i z + ⟪gradient (form.gIneq i) z, d⟫ ≤ 0) ∧
    (∀ j, ⟪gradient (form.hEq j) z, d⟫ = 0)}

theorem linEqualityDirectionCone_def (z : WithLp 2 (E × F)) :
    form.linEqualityDirectionCone z =
      {d | (∀ i, form.gIneq i z + ⟪gradient (form.gIneq i) z, d⟫ ≤ 0) ∧
        (∀ j, ⟪gradient (form.hEq j) z, d⟫ = 0)} := rfl

@[simp, grind =] theorem mem_linEqualityDirectionCone_iff {z d : WithLp 2 (E × F)} :
    d ∈ form.linEqualityDirectionCone z ↔
      (∀ i, form.gIneq i z + ⟪gradient (form.gIneq i) z, d⟫ ≤ 0) ∧
        (∀ j, ⟪gradient (form.hEq j) z, d⟫ = 0) := Iff.rfl

/-- First-order strict descent half-space `{w | ⟪gradient form.g z, w - z⟫ < 0}` at `z`. -/
def descentCone (z : WithLp 2 (E × F)) : Set (WithLp 2 (E × F)) :=
  {w | ⟪gradient form.g z, w - z⟫ < 0}

theorem descentCone_def (z : WithLp 2 (E × F)) :
    form.descentCone z = {w | ⟪gradient form.g z, w - z⟫ < 0} := rfl

@[simp, grind =] theorem mem_descentCone_iff {z w : WithLp 2 (E × F)} :
    w ∈ form.descentCone z ↔ ⟪gradient form.g z, w - z⟫ < 0 := Iff.rfl

/-- Optimality predicate for the linearized program over `form.linDirectionCone z`:
`dStar` lies in `form.linDirectionCone z` and minimizes `d ↦ ⟪gradient form.g z, d⟫` on it. -/
def IsLinProgramOptimal (z dStar : WithLp 2 (E × F)) : Prop :=
  dStar ∈ form.linDirectionCone z ∧
    IsMinOn (fun d ↦ ⟪gradient form.g z, d⟫) (form.linDirectionCone z) dStar

theorem isLinProgramOptimal_def (z dStar : WithLp 2 (E × F)) :
    form.IsLinProgramOptimal z dStar = (dStar ∈ form.linDirectionCone z ∧
      IsMinOn (fun d ↦ ⟪gradient form.g z, d⟫) (form.linDirectionCone z) dStar) := rfl

@[simp, grind =] theorem isLinProgramOptimal_iff {z dStar : WithLp 2 (E × F)} :
    form.IsLinProgramOptimal z dStar ↔ dStar ∈ form.linDirectionCone z ∧
      IsMinOn (fun d ↦ ⟪gradient form.g z, d⟫) (form.linDirectionCone z) dStar := Iff.rfl

/-- Optimality predicate for the equality-preserving linearized program over
`form.linEqualityDirectionCone z`. -/
def IsCNPZeroOptimal (z dStar : WithLp 2 (E × F)) : Prop :=
  dStar ∈ form.linEqualityDirectionCone z ∧
    IsMinOn (fun d ↦ ⟪gradient form.g z, d⟫) (form.linEqualityDirectionCone z) dStar

theorem isCNPZeroOptimal_def (z dStar : WithLp 2 (E × F)) :
    form.IsCNPZeroOptimal z dStar = (dStar ∈ form.linEqualityDirectionCone z ∧
      IsMinOn (fun d ↦ ⟪gradient form.g z, d⟫) (form.linEqualityDirectionCone z) dStar) := rfl

@[simp, grind =] theorem isCNPZeroOptimal_iff {z dStar : WithLp 2 (E × F)} :
    form.IsCNPZeroOptimal z dStar ↔ dStar ∈ form.linEqualityDirectionCone z ∧
      IsMinOn (fun d ↦ ⟪gradient form.g z, d⟫) (form.linEqualityDirectionCone z) dStar := Iff.rfl

/-- First-order KKT multiplier conditions at `z` with nonnegative inequality multipliers `u`
and unconstrained equality multipliers `v`: dual feasibility `0 ≤ u i`, complementary slackness
`u i * form.gIneq i z = 0`, and gradient stationarity. -/
def IsKKTMultipliers (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ i, u i * form.gIneq i z = 0) ∧
    gradient form.g z + (∑ i, u i • gradient (form.gIneq i) z) +
      (∑ j, v j • gradient (form.hEq j) z) = 0

theorem isKKTMultipliers_def (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ) :
    form.IsKKTMultipliers z u v = ((∀ i, 0 ≤ u i) ∧ (∀ i, u i * form.gIneq i z = 0) ∧
      gradient form.g z + (∑ i, u i • gradient (form.gIneq i) z) +
        (∑ j, v j • gradient (form.hEq j) z) = 0) := rfl

@[simp, grind =] theorem isKKTMultipliers_iff {z : WithLp 2 (E × F)} {u : Fin s → ℝ}
    {v : Fin r → ℝ} :
    form.IsKKTMultipliers z u v ↔ (∀ i, 0 ≤ u i) ∧ (∀ i, u i * form.gIneq i z = 0) ∧
      gradient form.g z + (∑ i, u i • gradient (form.gIneq i) z) +
        (∑ j, v j • gradient (form.hEq j) z) = 0 := Iff.rfl

variable {form}

/-- At any feasible point `z`, the zero direction belongs to `form.linDirectionCone z`. -/
theorem zero_mem_linDirectionCone {z : WithLp 2 (E × F)} (hz : z ∈ form.feasibleSet) :
    0 ∈ form.linDirectionCone z := by
  have hz' := (form.mem_feasibleSet_iff).1 hz
  simp only [mem_linDirectionCone_iff, inner_zero_right, add_zero]
  exact ⟨hz'.1, fun _ ↦ le_rfl⟩

/-- At any feasible point `z`, the zero direction belongs to `form.linEqualityDirectionCone z`. -/
theorem zero_mem_linEqualityDirectionCone {z : WithLp 2 (E × F)} (hz : z ∈ form.feasibleSet) :
    0 ∈ form.linEqualityDirectionCone z := by
  have hz' := (form.mem_feasibleSet_iff).1 hz
  refine (form.mem_linEqualityDirectionCone_iff).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa only [inner_zero_right, add_zero] using hz'.1 i
  · rw [inner_zero_right]

/-- `form.linEqualityDirectionCone z` is a subset of `form.linDirectionCone z`. -/
theorem linEqualityDirectionCone_subset_linDirectionCone (z : WithLp 2 (E × F)) :
    form.linEqualityDirectionCone z ⊆ form.linDirectionCone z :=
  fun _ hd ↦ ⟨hd.1, fun j ↦ (hd.2 j).le⟩

end Definitions

section Inclusions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {s r : ℕ}
  {form : ConvertibleForm E F s r}

private lemma inner_gradient_g_le (hdiff : form.IsDifferentiable) (z w : WithLp 2 (E × F)) :
    ⟪gradient form.g z, w - z⟫ ≤ form.g w - form.g z := by
  have hd := (form.isDifferentiable_iff).1 hdiff
  have hc := (form.isConvex_iff).1 hd.1
  exact hc.1.inner_gradient_sub_le (hd.2.2.1 z) w

private lemma inner_gradient_gIneq_le (hdiff : form.IsDifferentiable) (i : Fin s)
    (z w : WithLp 2 (E × F)) :
    ⟪gradient (form.gIneq i) z, w - z⟫ ≤ form.gIneq i w - form.gIneq i z := by
  have hd := (form.isDifferentiable_iff).1 hdiff
  have hc := (form.isConvex_iff).1 hd.1
  exact (hc.2.1 i).inner_gradient_sub_le (hd.2.2.2.1 i z) w

private lemma inner_gradient_hEq_le (hdiff : form.IsDifferentiable) (j : Fin r)
    (z w : WithLp 2 (E × F)) :
    ⟪gradient (form.hEq j) z, w - z⟫ ≤ form.hEq j w - form.hEq j z := by
  have hd := (form.isDifferentiable_iff).1 hdiff
  have hc := (form.isConvex_iff).1 hd.1
  exact (hc.2.2 j).inner_gradient_sub_le (hd.2.2.2.2 j z) w

/-- For a differentiable convertible form and any feasible points `zStar` and `w`, the displacement
`w - zStar` belongs to `form.linDirectionCone zStar`. -/
theorem sub_mem_linDirectionCone_of_mem_feasibleSet (hdiff : form.IsDifferentiable)
    {zStar w : WithLp 2 (E × F)} (hzStar : zStar ∈ form.feasibleSet)
    (hw : w ∈ form.feasibleSet) : w - zStar ∈ form.linDirectionCone zStar := by
  have hz' := (form.mem_feasibleSet_iff).1 hzStar
  have hw' := (form.mem_feasibleSet_iff).1 hw
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · linarith [inner_gradient_gIneq_le hdiff i zStar w, hw'.1 i]
  · linarith [inner_gradient_hEq_le hdiff j zStar w, hw'.2 j, hz'.2 j]

/-- For a differentiable convertible form and any feasible `zStar`, the feasible set is contained
in the translated linearized direction cone `(· + zStar) '' form.linDirectionCone zStar`. -/
theorem feasibleSet_subset_add_linDirectionCone (hdiff : form.IsDifferentiable)
    {zStar : WithLp 2 (E × F)} (hzStar : zStar ∈ form.feasibleSet) :
    form.feasibleSet ⊆ (· + zStar) '' form.linDirectionCone zStar :=
  fun w hw ↦ ⟨w - zStar, sub_mem_linDirectionCone_of_mem_feasibleSet hdiff hzStar hw,
    sub_add_cancel w zStar⟩

/-- For a differentiable convertible form and any `zStar ∈ form.exactSet f`, `form.exactSet f` is
contained in `(· + zStar) '' form.linDirectionCone zStar`. -/
theorem exactSet_subset_add_linDirectionCone {f : E → ℝ} (hdiff : form.IsDifferentiable)
    {zStar : WithLp 2 (E × F)} (hzStar : zStar ∈ form.exactSet f) :
    form.exactSet f ⊆ (· + zStar) '' form.linDirectionCone zStar :=
  (form.exactSet_subset_feasibleSet f).trans
    (feasibleSet_subset_add_linDirectionCone hdiff hzStar.1)

end Inclusions

section OptimalityTheorems

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {s r : ℕ}
  {form : ConvertibleForm E F s r}

private lemma dual_linear_farkas_ineq
    {Z ι₁ ι₂ : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [Fintype ι₁] [Fintype ι₂]
    (c : Z) (a : ι₁ → Z) (b : ι₁ → ℝ) (h : ι₂ → Z)
    (hb : ∀ i, b i ≤ 0)
    (himp : ∀ (d : Z) (t : ℝ), 0 ≤ t →
      (∀ i, b i * t + ⟪a i, d⟫ ≤ 0) → (∀ j, ⟪h j, d⟫ ≤ 0) → 0 ≤ ⟪c, d⟫) :
    ∃ (u : ι₁ → ℝ) (v : ι₂ → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ (∀ i, u i * b i = 0) ∧
      c + (∑ i, u i • a i) + (∑ j, v j • h j) = 0 := by
  classical
  let toDual := InnerProductSpace.toDual ℝ Z
  let fstL := ContinuousLinearMap.fst ℝ Z ℝ
  let sndL := ContinuousLinearMap.snd ℝ Z ℝ
  let L_ineq : ι₁ → StrongDual ℝ (Z × ℝ) := fun i ↦
    -((toDual (a i)).comp fstL) - (b i) • sndL
  let L_eq : ι₂ → StrongDual ℝ (Z × ℝ) := fun j ↦ -((toDual (h j)).comp fstL)
  let F_dual : ι₁ ⊕ ι₂ ⊕ Unit → StrongDual ℝ (Z × ℝ) :=
    Sum.elim L_ineq (Sum.elim L_eq (fun _ ↦ sndL))
  let L_obj : StrongDual ℝ (Z × ℝ) := (toDual c).comp fstL
  have hL_ineq_app : ∀ i d t, L_ineq i (d, t) = -⟪a i, d⟫ - b i * t := fun _ _ _ ↦ rfl
  have hL_eq_app : ∀ j d t, L_eq j (d, t) = -⟪h j, d⟫ := fun _ _ _ ↦ rfl
  have hL_obj_app : ∀ d t, L_obj (d, t) = ⟪c, d⟫ := fun _ _ ↦ rfl
  have hcone : ∀ p : Z × ℝ, (∀ k, 0 ≤ F_dual k p) → 0 ≤ L_obj p := by
    intro ⟨d, t⟩ hp
    have ht : 0 ≤ t := hp (Sum.inr (Sum.inr ()))
    have hineq : ∀ i, b i * t + ⟪a i, d⟫ ≤ 0 := fun i ↦ by
      have hi := hp (Sum.inl i)
      change L_ineq i (d, t) ≥ 0 at hi
      rw [hL_ineq_app] at hi
      linarith
    have heq : ∀ j, ⟪h j, d⟫ ≤ 0 := fun j ↦ by
      have hj := hp (Sum.inr (Sum.inl j))
      change L_eq j (d, t) ≥ 0 at hj
      rw [hL_eq_app] at hj
      linarith
    rw [hL_obj_app]
    exact himp d t ht hineq heq
  obtain ⟨coeff, hcoeff_nonneg, hcoeff_sum⟩ :=
    Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg F_dual L_obj hcone
  let u : ι₁ → ℝ := fun i ↦ coeff (Sum.inl i)
  let v : ι₂ → ℝ := fun j ↦ coeff (Sum.inr (Sum.inl j))
  let mu0 : ℝ := coeff (Sum.inr (Sum.inr ()))
  have hu : ∀ i, 0 ≤ u i := fun i ↦ hcoeff_nonneg (Sum.inl i)
  have hv : ∀ j, 0 ≤ v j := fun j ↦ hcoeff_nonneg (Sum.inr (Sum.inl j))
  have hmu0 : 0 ≤ mu0 := hcoeff_nonneg (Sum.inr (Sum.inr ()))
  have heval : ∀ d t, (∑ i, u i * (-⟪a i, d⟫ - b i * t)) +
      (∑ j, v j * (-⟪h j, d⟫)) + mu0 * t = ⟪c, d⟫ := by
    intro d t
    have hev : (∑ i, u i * (-⟪a i, d⟫ - b i * t)) +
        ((∑ j, v j * (-⟪h j, d⟫)) + mu0 * t) = ⟪c, d⟫ := by
      have h0 := congr_arg (fun Φ : StrongDual ℝ (Z × ℝ) ↦ Φ (d, t)) hcoeff_sum
      simpa [u, v, mu0, F_dual, sndL, hL_ineq_app, hL_eq_app, hL_obj_app,
        Fintype.sum_sum_type] using h0
    linarith
  have hstat : c + (∑ i, u i • a i) + (∑ j, v j • h j) = 0 := by
    refine ext_inner_right ℝ fun d ↦ ?_
    have hd0 := heval d 0
    simp only [mul_zero, sub_zero, add_zero] at hd0
    have hsum1 : ∑ i : ι₁, u i * (-⟪a i, d⟫) = -(∑ i : ι₁, u i * ⟪a i, d⟫) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 : ∑ j : ι₂, v j * (-⟪h j, d⟫) = -(∑ j : ι₂, v j * ⟪h j, d⟫) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [inner_add_left, sum_inner, real_inner_smul_left, inner_zero_left]
    linarith [hsum1, hsum2, hd0]
  have hcompl : ∀ i, u i * b i = 0 := by
    have h01 := heval 0 1
    simp only [inner_zero_right, neg_zero, zero_sub, mul_one, mul_zero,
      Finset.sum_const_zero, add_zero] at h01
    have hterm : ∀ i ∈ Finset.univ, 0 ≤ u i * (-b i) :=
      fun i _ ↦ mul_nonneg (hu i) (neg_nonneg.2 (hb i))
    have hsum_le : ∑ i : ι₁, u i * (-b i) ≤ 0 := by
      have : (∑ i : ι₁, u i * (-b i)) + mu0 = 0 := by
        calc (∑ i : ι₁, u i * (-b i)) + mu0
            = (∑ i : ι₁, u i * (-b i)) + mu0 := rfl
          _ = 0 := h01
      linarith
    have hsum_zero : ∑ i : ι₁, u i * (-b i) = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg hterm)
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum_zero i (Finset.mem_univ i)
    linarith
  exact ⟨u, v, hu, hv, hcompl, hstat⟩

private lemma dual_linear_farkas_eq
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {s r : ℕ} (c : Z) (a : Fin s → Z) (b : Fin s → ℝ) (h : Fin r → Z)
    (hb : ∀ i, b i ≤ 0)
    (himp : ∀ (d : Z) (t : ℝ), 0 ≤ t →
      (∀ i, b i * t + ⟪a i, d⟫ ≤ 0) → (∀ j, ⟪h j, d⟫ = 0) → 0 ≤ ⟪c, d⟫) :
    ∃ (u : Fin s → ℝ) (v : Fin r → ℝ),
      (∀ i, 0 ≤ u i) ∧ (∀ i, u i * b i = 0) ∧
      c + (∑ i, u i • a i) + (∑ j, v j • h j) = 0 := by
  let hPair : Fin r ⊕ Fin r → Z := Sum.elim h (fun j ↦ -h j)
  have himp' : ∀ (d : Z) (t : ℝ), 0 ≤ t →
      (∀ i, b i * t + ⟪a i, d⟫ ≤ 0) → (∀ k : Fin r ⊕ Fin r, ⟪hPair k, d⟫ ≤ 0) → 0 ≤ ⟪c, d⟫ := by
    intro d t ht hineq heq
    refine himp d t ht hineq fun j ↦ ?_
    have h1 : ⟪h j, d⟫ ≤ 0 := heq (Sum.inl j)
    have h2 : -⟪h j, d⟫ ≤ 0 := by simpa [hPair, inner_neg_left] using heq (Sum.inr j)
    linarith
  obtain ⟨u, w, hu, _, hcompl, hstat⟩ := dual_linear_farkas_ineq c a b hPair hb himp'
  let v : Fin r → ℝ := fun j ↦ w (Sum.inl j) - w (Sum.inr j)
  refine ⟨u, v, hu, hcompl, ?_⟩
  have hsum_v : ∑ j : Fin r, v j • h j = ∑ k : Fin r ⊕ Fin r, w k • hPair k := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [v, hPair, Sum.elim_inl, Sum.elim_inr, smul_neg, sub_eq_add_neg, add_smul, neg_smul]
  rwa [hsum_v]

/-- First-order linearized-program global optimality and KKT multiplier existence:
if `zStar ∈ form.exactSet f` and `dStar` minimizes `d ↦ ⟪gradient form.g zStar, d⟫` on
`form.linDirectionCone zStar` with `0 ≤ ⟪gradient form.g zStar, dStar⟫`, then `zStar` minimizes
`form.g` on `form.feasibleSet`, `fstLp zStar` minimizes `f` on `Set.univ`, and there exist
nonnegative multipliers `(u, v)` satisfying complementary slackness and gradient stationarity. -/
theorem isMinOn_and_exists_kkt_of_isLinProgramOptimal {f : E → ℝ}
    (hrep : form.Represents f) (hdiff : form.IsDifferentiable)
    {zStar dStar : WithLp 2 (E × F)} (hzStar : zStar ∈ form.exactSet f)
    (hdStar : form.IsLinProgramOptimal zStar dStar)
    (hnonneg : 0 ≤ ⟪gradient form.g zStar, dStar⟫) :
    IsMinOn form.g form.feasibleSet zStar ∧
      IsMinOn f Set.univ (fstLp zStar) ∧
      ∃ (u : Fin s → ℝ) (v : Fin r → ℝ),
        (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ (∀ i, u i * form.gIneq i zStar = 0) ∧
        gradient form.g zStar + (∑ i, u i • gradient (form.gIneq i) zStar) +
          (∑ j, v j • gradient (form.hEq j) zStar) = 0 := by
  have hd_min := ((form.isLinProgramOptimal_iff).1 hdStar).2
  have hmin_feas : IsMinOn form.g form.feasibleSet zStar := by
    rw [isMinOn_iff]
    intro w hw
    have hw_cone := sub_mem_linDirectionCone_of_mem_feasibleSet hdiff hzStar.1 hw
    have hgrad_le : ⟪gradient form.g zStar, dStar⟫ ≤ ⟪gradient form.g zStar, w - zStar⟫ :=
      hd_min hw_cone
    have hconv_le := inner_gradient_g_le hdiff zStar w
    linarith
  have hmin_uop : IsMinOn f Set.univ (fstLp zStar) :=
    (form.isMinOn_feasibleSet_mem_exactSet hrep hzStar.1 hmin_feas).2
  have hb : ∀ i, form.gIneq i zStar ≤ 0 := ((form.mem_feasibleSet_iff).1 hzStar.1).1
  have himp : ∀ (d : WithLp 2 (E × F)) (t : ℝ), 0 ≤ t →
      (∀ i, form.gIneq i zStar * t + ⟪gradient (form.gIneq i) zStar, d⟫ ≤ 0) →
      (∀ j, ⟪gradient (form.hEq j) zStar, d⟫ ≤ 0) →
      0 ≤ ⟪gradient form.g zStar, d⟫ := by
    intro d t ht hineq heq
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · by_contra! hlt
      have hd_plus : dStar + d ∈ form.linDirectionCone zStar := by
        have hd_mem := ((form.isLinProgramOptimal_iff).1 hdStar).1
        have hd_mem' := (form.mem_linDirectionCone_iff).1 hd_mem
        refine (form.mem_linDirectionCone_iff).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · have hi := hineq i
          rw [mul_zero, zero_add] at hi
          rw [inner_add_right]
          linarith [hd_mem'.1 i]
        · rw [inner_add_right]
          linarith [hd_mem'.2 j, heq j]
      have hmin_le : ⟪gradient form.g zStar, dStar⟫ ≤ ⟪gradient form.g zStar, dStar + d⟫ :=
        hd_min hd_plus
      rw [inner_add_right] at hmin_le
      linarith
    · have ht_inv_pos : 0 < t⁻¹ := inv_pos.2 ht_pos
      have hscaled : t⁻¹ • d ∈ form.linDirectionCone zStar := by
        refine (form.mem_linDirectionCone_iff).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
        · rw [inner_smul_right]
          have h1 : t⁻¹ * (form.gIneq i zStar * t + ⟪gradient (form.gIneq i) zStar, d⟫) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos ht_inv_pos.le (hineq i)
          have hmul : t⁻¹ * (form.gIneq i zStar * t) = form.gIneq i zStar := by
            field_simp [ht_pos.ne']
          linarith
        · rw [inner_smul_right]
          exact mul_nonpos_of_nonneg_of_nonpos ht_inv_pos.le (heq j)
      have hle : 0 ≤ t⁻¹ * ⟪gradient form.g zStar, d⟫ := by
        have hmin_t : ⟪gradient form.g zStar, dStar⟫ ≤ ⟪gradient form.g zStar, t⁻¹ • d⟫ :=
          hd_min hscaled
        have := hnonneg.trans hmin_t
        rwa [inner_smul_right] at this
      have hmul : t * (t⁻¹ * ⟪gradient form.g zStar, d⟫) = ⟪gradient form.g zStar, d⟫ := by
        field_simp [ht_pos.ne']
      rw [← hmul]
      exact mul_nonneg ht_pos.le hle
  obtain ⟨u, v, hu, hv, hcompl, hstat⟩ := dual_linear_farkas_ineq
    (gradient form.g zStar) (fun i ↦ gradient (form.gIneq i) zStar)
    (fun i ↦ form.gIneq i zStar) (fun j ↦ gradient (form.hEq j) zStar) hb himp
  exact ⟨hmin_feas, hmin_uop, u, v, hu, hv, hcompl, hstat⟩

/-- Optimality from the restricted nonlinear linearized program over `form.exactSet f`:
if `zStar ∈ form.exactSet f` minimizes `z ↦ ⟪gradient form.g zStar, z - zStar⟫` on
`{z ∈ form.exactSet f | z - zStar ∈ form.linDirectionCone zStar}`, then `zStar` minimizes
`form.g` on `form.feasibleSet` and `fstLp zStar` minimizes `f` on `Set.univ`. -/
theorem isMinOn_of_isMinOn_cnpp {f : E → ℝ}
    (hrep : form.Represents f) (hdiff : form.IsDifferentiable)
    {zStar : WithLp 2 (E × F)} (hzStar : zStar ∈ form.exactSet f)
    (hmin : IsMinOn (fun z ↦ ⟪gradient form.g zStar, z - zStar⟫)
      {z ∈ form.exactSet f | z - zStar ∈ form.linDirectionCone zStar} zStar) :
    IsMinOn form.g form.feasibleSet zStar ∧ IsMinOn f Set.univ (fstLp zStar) := by
  have hmin_uop : IsMinOn f Set.univ (fstLp zStar) := by
    rw [isMinOn_univ_iff]
    intro x
    obtain ⟨y, hy⟩ := hrep.exists_mem_exactSet x
    have hy_sub : pairLp x y - zStar ∈ form.linDirectionCone zStar :=
      sub_mem_linDirectionCone_of_mem_feasibleSet hdiff hzStar.1 hy.1
    have hgrad_nonneg : 0 ≤ ⟪gradient form.g zStar, pairLp x y - zStar⟫ := by
      have hmin' : ⟪gradient form.g zStar, zStar - zStar⟫ ≤
          ⟪gradient form.g zStar, pairLp x y - zStar⟫ := hmin ⟨hy, hy_sub⟩
      simpa only [sub_self, inner_zero_right] using hmin'
    have hconv_le := inner_gradient_g_le hdiff zStar (pairLp x y)
    have hgx : form.g (pairLp x y) = f x := by simpa [fstLp_pairLp] using hy.2
    have hgz : form.g zStar = f (fstLp zStar) := hzStar.2
    linarith
  have hmem_pair : pairLp (fstLp zStar) (sndLp zStar) ∈ form.exactSet f := by
    simpa [pairLp_fstLp_sndLp] using hzStar
  have hmin_feas : IsMinOn form.g form.feasibleSet zStar := by
    simpa [pairLp_fstLp_sndLp] using
      (form.isMinOn_univ_iff_isMinOn_feasibleSet hrep hmem_pair).1 hmin_uop
  exact ⟨hmin_feas, hmin_uop⟩

/-- Contrapositive characterization of non-optimality at `zStar ∈ form.exactSet f`:
if `zStar` is not a global minimizer of `form.g` on `form.feasibleSet`, then there exists
`z ∈ form.exactSet f` with `⟪gradient form.g zStar, z - zStar⟫ < 0`. -/
theorem exists_mem_exactSet_inner_gradient_lt_zero_of_not_isMinOn {f : E → ℝ}
    (hrep : form.Represents f) (hdiff : form.IsDifferentiable)
    {zStar : WithLp 2 (E × F)} (hzStar : zStar ∈ form.exactSet f)
    (hnot : ¬ IsMinOn form.g form.feasibleSet zStar) :
    ∃ z ∈ form.exactSet f, ⟪gradient form.g zStar, z - zStar⟫ < 0 := by
  by_contra! hge
  have hmin_cnpp : IsMinOn (fun z ↦ ⟪gradient form.g zStar, z - zStar⟫)
      {z ∈ form.exactSet f | z - zStar ∈ form.linDirectionCone zStar} zStar := by
    rw [isMinOn_iff]
    intro z hz
    simpa only [sub_self, inner_zero_right] using hge z hz.1
  exact hnot (isMinOn_of_isMinOn_cnpp hrep hdiff hzStar hmin_cnpp).1

/-- Sufficient KKT condition with nonnegative inequality and equality multipliers:
if `zStar ∈ form.exactSet f` satisfies `form.IsKKTMultipliers zStar u v` with `0 ≤ v j` for all
`j`, then `zStar` minimizes `form.g` on `form.feasibleSet` and `fstLp zStar` minimizes `f` on
`Set.univ`. -/
theorem isMinOn_of_nonneg_kkt {f : E → ℝ}
    (hrep : form.Represents f) (hdiff : form.IsDifferentiable)
    {zStar : WithLp 2 (E × F)} (hzStar : zStar ∈ form.exactSet f)
    {u : Fin s → ℝ} {v : Fin r → ℝ}
    (hkkt : form.IsKKTMultipliers zStar u v) (hv : ∀ j, 0 ≤ v j) :
    IsMinOn form.g form.feasibleSet zStar ∧ IsMinOn f Set.univ (fstLp zStar) := by
  obtain ⟨hu, hcompl, hstat⟩ := (form.isKKTMultipliers_iff).1 hkkt
  have hmin_feas : IsMinOn form.g form.feasibleSet zStar := by
    rw [isMinOn_iff]
    intro w hw
    have hw' := (form.mem_feasibleSet_iff).1 hw
    have hz' := (form.mem_feasibleSet_iff).1 hzStar.1
    have hdot_zero : ⟪gradient form.g zStar + (∑ i, u i • gradient (form.gIneq i) zStar) +
        (∑ j, v j • gradient (form.hEq j) zStar), w - zStar⟫ = 0 := by
      rw [hstat, inner_zero_left]
    rw [inner_add_left, inner_add_left, sum_inner, sum_inner] at hdot_zero
    have hg_le := inner_gradient_g_le hdiff zStar w
    have hineq_le : ∑ i, ⟪u i • gradient (form.gIneq i) zStar, w - zStar⟫ ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      rw [real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left (inner_gradient_gIneq_le hdiff i zStar w) (hu i)
      have h2 : u i * form.gIneq i w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hu i) (hw'.1 i)
      linarith [hcompl i]
    have heq_le : ∑ j, ⟪v j • gradient (form.hEq j) zStar, w - zStar⟫ ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ ?_
      rw [real_inner_smul_left]
      have h1 := mul_le_mul_of_nonneg_left (inner_gradient_hEq_le hdiff j zStar w) (hv j)
      rw [hw'.2 j, hz'.2 j, sub_self, mul_zero] at h1
      exact h1
    linarith
  exact ⟨hmin_feas, (form.isMinOn_feasibleSet_mem_exactSet hrep hzStar.1 hmin_feas).2⟩

/-- Unconstrained-style gradient stationarity criterion:
if `zStar ∈ form.exactSet f` and `gradient form.g zStar = 0`, then `zStar` minimizes `form.g` on
`form.feasibleSet` and `fstLp zStar` minimizes `f` on `Set.univ`. -/
theorem isMinOn_of_gradient_eq_zero {f : E → ℝ}
    (hrep : form.Represents f) (hdiff : form.IsDifferentiable)
    {zStar : WithLp 2 (E × F)} (hzStar : zStar ∈ form.exactSet f)
    (hgrad : gradient form.g zStar = 0) :
    IsMinOn form.g form.feasibleSet zStar ∧ IsMinOn f Set.univ (fstLp zStar) := by
  refine isMinOn_of_nonneg_kkt hrep hdiff hzStar (u := 0) (v := 0) ?_ (fun _ ↦ le_rfl)
  simp [isKKTMultipliers_iff, hgrad]

/-- Descent-cone disjointness criterion: if `form.feasibleSet` is disjoint from
`form.descentCone zStar` at `zStar ∈ form.exactSet f`, then `zStar` minimizes `form.g` on
`form.feasibleSet` and `fstLp zStar` minimizes `f` on `Set.univ`. -/
theorem isMinOn_of_disjoint_descentCone {f : E → ℝ}
    (hrep : form.Represents f) (hdiff : form.IsDifferentiable)
    {zStar : WithLp 2 (E × F)} (hzStar : zStar ∈ form.exactSet f)
    (hdisj : Disjoint form.feasibleSet (form.descentCone zStar)) :
    IsMinOn form.g form.feasibleSet zStar ∧ IsMinOn f Set.univ (fstLp zStar) := by
  have hmin_feas : IsMinOn form.g form.feasibleSet zStar := by
    rw [isMinOn_iff]
    intro w hw
    have hw_not : w ∉ form.descentCone zStar := Set.disjoint_left.1 hdisj hw
    rw [form.mem_descentCone_iff, not_lt] at hw_not
    linarith [inner_gradient_g_le hdiff zStar w]
  exact ⟨hmin_feas, (form.isMinOn_feasibleSet_mem_exactSet hrep hzStar.1 hmin_feas).2⟩

/-- Off-`linEqualityDirectionCone` lower bound from descent-cone disjointness:
if `form.feasibleSet ∩ ((· + zStar) '' (T \ T₀))` is disjoint from `form.descentCone zStar`,
then `form.g zStar ≤ form.g w` on that intersection (and hence on `form.exactSet f ∩ ...`). -/
theorem isMinOn_diff_linEqualityDirectionCone_of_disjoint
    (hdiff : form.IsDifferentiable) {zStar : WithLp 2 (E × F)}
    (hdisj : Disjoint (form.feasibleSet ∩
      ((· + zStar) '' (form.linDirectionCone zStar \ form.linEqualityDirectionCone zStar)))
      (form.descentCone zStar)) :
    IsMinOn form.g (form.feasibleSet ∩
      ((· + zStar) '' (form.linDirectionCone zStar \ form.linEqualityDirectionCone zStar)))
      zStar := by
  rw [isMinOn_iff]
  intro w hw
  have hw_not : w ∉ form.descentCone zStar := Set.disjoint_left.1 hdisj hw
  rw [form.mem_descentCone_iff, not_lt] at hw_not
  linarith [inner_gradient_g_le hdiff zStar w]

private lemma exists_isCNPZeroOptimal_iff_exists_isKKTMultipliers_aux
    {zStar : WithLp 2 (E × F)} (hzStar : zStar ∈ form.feasibleSet) :
    (∃ dStar, form.IsCNPZeroOptimal zStar dStar ∧ 0 ≤ ⟪gradient form.g zStar, dStar⟫) ↔
      ∃ (u : Fin s → ℝ) (v : Fin r → ℝ), form.IsKKTMultipliers zStar u v := by
  constructor
  · rintro ⟨dStar, hdStar, hnonneg⟩
    obtain ⟨hd_mem, hd_min⟩ := (form.isCNPZeroOptimal_iff).1 hdStar
    have hd_mem' := (form.mem_linEqualityDirectionCone_iff).1 hd_mem
    have hb : ∀ i, form.gIneq i zStar ≤ 0 := ((form.mem_feasibleSet_iff).1 hzStar).1
    have himp : ∀ (d : WithLp 2 (E × F)) (t : ℝ), 0 ≤ t →
        (∀ i, form.gIneq i zStar * t + ⟪gradient (form.gIneq i) zStar, d⟫ ≤ 0) →
        (∀ j, ⟪gradient (form.hEq j) zStar, d⟫ = 0) →
        0 ≤ ⟪gradient form.g zStar, d⟫ := by
      intro d t ht hineq heq
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · by_contra! hlt
        have hd_plus : dStar + d ∈ form.linEqualityDirectionCone zStar := by
          refine (form.mem_linEqualityDirectionCone_iff).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · have hi := hineq i
            rw [mul_zero, zero_add] at hi
            rw [inner_add_right]
            linarith [hd_mem'.1 i]
          · rw [inner_add_right, hd_mem'.2 j, heq j, add_zero]
        have hmin_le : ⟪gradient form.g zStar, dStar⟫ ≤ ⟪gradient form.g zStar, dStar + d⟫ :=
          hd_min hd_plus
        rw [inner_add_right] at hmin_le
        linarith
      · have ht_inv_pos : 0 < t⁻¹ := inv_pos.2 ht_pos
        have hscaled : t⁻¹ • d ∈ form.linEqualityDirectionCone zStar := by
          refine (form.mem_linEqualityDirectionCone_iff).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · rw [inner_smul_right]
            have h1 : t⁻¹ * (form.gIneq i zStar * t + ⟪gradient (form.gIneq i) zStar, d⟫) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos ht_inv_pos.le (hineq i)
            have hmul : t⁻¹ * (form.gIneq i zStar * t) = form.gIneq i zStar := by
              field_simp [ht_pos.ne']
            linarith
          · rw [inner_smul_right, heq j, mul_zero]
        have hle : 0 ≤ t⁻¹ * ⟪gradient form.g zStar, d⟫ := by
          have hmin_t : ⟪gradient form.g zStar, dStar⟫ ≤ ⟪gradient form.g zStar, t⁻¹ • d⟫ :=
            hd_min hscaled
          have := hnonneg.trans hmin_t
          rwa [inner_smul_right] at this
        have hmul : t * (t⁻¹ * ⟪gradient form.g zStar, d⟫) = ⟪gradient form.g zStar, d⟫ := by
          field_simp [ht_pos.ne']
        rw [← hmul]
        exact mul_nonneg ht_pos.le hle
    obtain ⟨u, v, hu, hcompl, hstat⟩ := dual_linear_farkas_eq
      (gradient form.g zStar) (fun i ↦ gradient (form.gIneq i) zStar)
      (fun i ↦ form.gIneq i zStar) (fun j ↦ gradient (form.hEq j) zStar) hb himp
    exact ⟨u, v, (form.isKKTMultipliers_iff).2 ⟨hu, hcompl, hstat⟩⟩
  · rintro ⟨u, v, hkkt⟩
    obtain ⟨hu, hcompl, hstat⟩ := (form.isKKTMultipliers_iff).1 hkkt
    refine ⟨0, (form.isCNPZeroOptimal_iff).2 ⟨zero_mem_linEqualityDirectionCone hzStar,
      fun d hd ↦ ?_⟩, by simp⟩
    have hd' := (form.mem_linEqualityDirectionCone_iff).1 hd
    have hdot : ⟪gradient form.g zStar, d⟫ =
        -(∑ i, u i * ⟪gradient (form.gIneq i) zStar, d⟫) -
          (∑ j, v j * ⟪gradient (form.hEq j) zStar, d⟫) := by
      have h0 : ⟪gradient form.g zStar + (∑ i, u i • gradient (form.gIneq i) zStar) +
          (∑ j, v j • gradient (form.hEq j) zStar), d⟫ = 0 := by
        rw [hstat, inner_zero_left]
      rw [inner_add_left, inner_add_left, sum_inner, sum_inner] at h0
      simp only [real_inner_smul_left] at h0
      linarith
    have heq_zero : ∑ j, v j * ⟪gradient (form.hEq j) zStar, d⟫ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hd'.2 j, mul_zero]
    have hineq_nonneg : 0 ≤ -(∑ i, u i * ⟪gradient (form.gIneq i) zStar, d⟫) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have h1 : form.gIneq i zStar ≤ -⟪gradient (form.gIneq i) zStar, d⟫ := by linarith [hd'.1 i]
      have h2 : u i * form.gIneq i zStar ≤ u i * (-⟪gradient (form.gIneq i) zStar, d⟫) :=
        mul_le_mul_of_nonneg_left h1 (hu i)
      linarith [hcompl i]
    have hd_nonneg : 0 ≤ ⟪gradient form.g zStar, d⟫ := by linarith
    simpa [inner_zero_right] using hd_nonneg

/-- Global optimality and unconstrained-equality KKT multiplier existence under `(CNP0)`
optimality, assuming either all `exactSet` displacements lie in `linEqualityDirectionCone zStar`
or the off-`linEqualityDirectionCone` feasible part is disjoint from `descentCone zStar`. -/
theorem isMinOn_and_exists_kkt_of_isCNPZeroOptimal {f : E → ℝ}
    (hrep : form.Represents f) (hdiff : form.IsDifferentiable)
    {zStar dStar : WithLp 2 (E × F)} (hzStar : zStar ∈ form.exactSet f)
    (hcond : (∀ z ∈ form.exactSet f, z - zStar ∈ form.linEqualityDirectionCone zStar) ∨
      Disjoint (form.feasibleSet ∩
        ((· + zStar) '' (form.linDirectionCone zStar \ form.linEqualityDirectionCone zStar)))
        (form.descentCone zStar))
    (hdStar : form.IsCNPZeroOptimal zStar dStar)
    (hnonneg : 0 ≤ ⟪gradient form.g zStar, dStar⟫) :
    IsMinOn form.g form.feasibleSet zStar ∧
      IsMinOn f Set.univ (fstLp zStar) ∧
      ∃ (u : Fin s → ℝ) (v : Fin r → ℝ), form.IsKKTMultipliers zStar u v := by
  have hd_min := ((form.isCNPZeroOptimal_iff).1 hdStar).2
  have hmin_feas : IsMinOn form.g form.feasibleSet zStar := by
    rcases hcond with hsub | hdisj
    · have hmin_ex : IsMinOn form.g (form.exactSet f) zStar := by
        rw [isMinOn_iff]
        intro z hz
        have hgrad_le : ⟪gradient form.g zStar, dStar⟫ ≤ ⟪gradient form.g zStar, z - zStar⟫ :=
          hd_min (hsub z hz)
        have hconv_le := inner_gradient_g_le hdiff zStar z
        linarith
      have hmem_pair : pairLp (fstLp zStar) (sndLp zStar) ∈ form.exactSet f := by
        simpa [pairLp_fstLp_sndLp] using hzStar
      have hmin_ex' : IsMinOn form.g (form.exactSet f) (pairLp (fstLp zStar) (sndLp zStar)) := by
        simpa [pairLp_fstLp_sndLp] using hmin_ex
      have hmin_uop := (form.isMinOn_univ_iff_isMinOn_exactSet hrep hmem_pair).2 hmin_ex'
      simpa [pairLp_fstLp_sndLp] using
        (form.isMinOn_univ_iff_isMinOn_feasibleSet hrep hmem_pair).1 hmin_uop
    · rw [isMinOn_iff]
      intro w hw
      by_cases hw0 : w - zStar ∈ form.linEqualityDirectionCone zStar
      · have hgrad_le : ⟪gradient form.g zStar, dStar⟫ ≤ ⟪gradient form.g zStar, w - zStar⟫ :=
          hd_min hw0
        have hconv_le := inner_gradient_g_le hdiff zStar w
        linarith
      · have hw_cone : w - zStar ∈ form.linDirectionCone zStar :=
          sub_mem_linDirectionCone_of_mem_feasibleSet hdiff hzStar.1 hw
        exact isMinOn_diff_linEqualityDirectionCone_of_disjoint hdiff hdisj
          ⟨hw, w - zStar, ⟨hw_cone, hw0⟩, sub_add_cancel w zStar⟩
  have hmin_uop := (form.isMinOn_feasibleSet_mem_exactSet hrep hzStar.1 hmin_feas).2
  have hkkt := (exists_isCNPZeroOptimal_iff_exists_isKKTMultipliers_aux hzStar.1).1
    ⟨dStar, hdStar, hnonneg⟩
  exact ⟨hmin_feas, hmin_uop, hkkt⟩

/-- Global optimality from unconstrained-equality KKT multipliers under the equality-cone or
descent-cone disjointness condition. -/
theorem isMinOn_of_kkt_of_linEquality_or_disjoint {f : E → ℝ}
    (hrep : form.Represents f) (hdiff : form.IsDifferentiable)
    {zStar : WithLp 2 (E × F)} (hzStar : zStar ∈ form.exactSet f)
    (hcond : (∀ z ∈ form.exactSet f, z - zStar ∈ form.linEqualityDirectionCone zStar) ∨
      Disjoint (form.feasibleSet ∩
        ((· + zStar) '' (form.linDirectionCone zStar \ form.linEqualityDirectionCone zStar)))
        (form.descentCone zStar))
    {u : Fin s → ℝ} {v : Fin r → ℝ} (hkkt : form.IsKKTMultipliers zStar u v) :
    IsMinOn form.g form.feasibleSet zStar ∧ IsMinOn f Set.univ (fstLp zStar) := by
  obtain ⟨dStar, hdStar, hnonneg⟩ :=
    (exists_isCNPZeroOptimal_iff_exists_isKKTMultipliers_aux hzStar.1).2 ⟨u, v, hkkt⟩
  obtain ⟨h1, h2, _⟩ :=
    isMinOn_and_exists_kkt_of_isCNPZeroOptimal hrep hdiff hzStar hcond hdStar hnonneg
  exact ⟨h1, h2⟩

/-- Equivalence between `(CNP0)` optimality with nonnegative optimal value and existence of
first-order KKT multipliers `(u, v)` with `0 ≤ u` and unconstrained `v`. -/
theorem exists_isCNPZeroOptimal_iff_exists_isKKTMultipliers {f : E → ℝ}
    {zStar : WithLp 2 (E × F)} (hzStar : zStar ∈ form.exactSet f) :
    (∃ dStar, form.IsCNPZeroOptimal zStar dStar ∧ 0 ≤ ⟪gradient form.g zStar, dStar⟫) ↔
      ∃ (u : Fin s → ℝ) (v : Fin r → ℝ), form.IsKKTMultipliers zStar u v :=
  exists_isCNPZeroOptimal_iff_exists_isKKTMultipliers_aux hzStar.1

end OptimalityTheorems

end ConvertibleForm

section CounterexampleAndExample5

private noncomputable def sndProj0 :
    WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0) ∘L sndLpCLM

private lemma hasGradientAt_of_clm
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (L : StrongDual ℝ Z) (v : Z) (hv : ∀ d, L d = ⟪v, d⟫) (z : Z) :
    HasGradientAt L v z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : L = InnerProductSpace.toDual ℝ Z v := by
    ext d; simp [InnerProductSpace.toDual_apply_apply, hv d]
  rw [← heq]
  exact L.hasFDerivAt

private lemma hasGradientAt_negNormSq_g :
    HasGradientAt negNormSqForm.g (pairLp (0 : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)))) 0 := by
  have hg : negNormSqForm.g = ⇑(-sndProj0) := by
    ext z; rfl
  rw [hg]
  refine hasGradientAt_of_clm (-sndProj0) _ (fun d ↦ ?_) 0
  rw [← pairLp_fstLp_sndLp d, inner_pairLp, inner_zero_left, zero_add, PiLp.inner_apply,
    Fin.sum_univ_one]
  simp [sndProj0]

private lemma hasGradientAt_negNormSq_hEq :
    HasGradientAt (negNormSqForm.hEq 0) (pairLp (0 : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)))) 0 := by
  have hh : negNormSqForm.hEq 0 = fun z ↦ ‖fstLpCLM z‖ ^ 2 - sndProj0 z := by
    ext z; rfl
  rw [hh, hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun z ↦ ‖fstLpCLM z‖ ^ 2)
      (2 • (innerSL ℝ (fstLpCLM (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 1))))).comp fstLpCLM) 0 :=
    fstLpCLM.hasFDerivAt.norm_sq
  have h1' : HasFDerivAt (fun z ↦ ‖fstLpCLM z‖ ^ 2)
      (0 : StrongDual ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))) 0 := by
    simpa [map_zero] using h1
  have hsub := h1'.sub sndProj0.hasFDerivAt
  have heq : InnerProductSpace.toDual ℝ
      (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
      (pairLp (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ (-1 : ℝ)))) =
      0 - sndProj0 := by
    ext d
    simp only [InnerProductSpace.toDual_apply_apply, zero_sub, sndProj0]
    rw [← pairLp_fstLp_sndLp d, inner_pairLp, inner_zero_left, zero_add, PiLp.inner_apply,
      Fin.sum_univ_one]
    simp
  rw [heq]
  exact hsub

/-- Sharpness witness for the equality-cone / descent-cone condition:
at `zStar = 0` on `negNormSqForm` representing `negNormSqFun`, `(CNP0)` optimality and
unconstrained-equality KKT multipliers both hold, yet `0` minimizes neither `negNormSqFun` on
`Set.univ` nor `negNormSqForm.g` on `negNormSqForm.feasibleSet`. -/
theorem exists_isCNPZeroOptimal_not_isMinOn :
    ∃ (form : ConvertibleForm (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) 1 1)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (zStar dStar : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))),
      form.Represents f ∧ form.IsDifferentiable ∧ zStar ∈ form.exactSet f ∧
      form.IsCNPZeroOptimal zStar dStar ∧ 0 ≤ ⟪gradient form.g zStar, dStar⟫ ∧
      (∃ (u : Fin 1 → ℝ) (v : Fin 1 → ℝ), form.IsKKTMultipliers zStar u v) ∧
      ¬ IsMinOn f Set.univ (fstLp zStar) ∧ ¬ IsMinOn form.g form.feasibleSet zStar := by
  have hprops := negNormSqForm_properties
  have hrep : negNormSqForm.Represents negNormSqFun := hprops.1.represents
  have hdiff : negNormSqForm.IsDifferentiable := hprops.2.1.isDifferentiable
  have hmem : (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) ∈
      negNormSqForm.exactSet negNormSqFun := by
    have hfeas : (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) ∈
        negNormSqForm.feasibleSet := by
      rw [mem_feasibleSet_negNormSqForm_iff]
      simp
    have hge : negNormSqForm.g 0 = negNormSqFun (fstLp (0 : WithLp 2
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))) := by
      change -(sndLp (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))) 0 =
        negNormSqFun 0
      simp [negNormSqFun_def]
    exact ⟨hfeas, hge⟩
  have hg0 := hasGradientAt_negNormSq_g.gradient
  have hh0 := hasGradientAt_negNormSq_hEq.gradient
  have hcnp0 : negNormSqForm.IsCNPZeroOptimal 0 0 := by
    refine (negNormSqForm.isCNPZeroOptimal_iff).2
      ⟨ConvertibleForm.zero_mem_linEqualityDirectionCone hmem.1, fun d hd ↦ ?_⟩
    have hd' := (negNormSqForm.mem_linEqualityDirectionCone_iff).1 hd
    have hheq := hd'.2 0
    rw [hh0] at hheq
    have hle : (0 : ℝ) ≤ ⟪gradient negNormSqForm.g 0, d⟫ := by
      rw [hg0, hheq]
    simpa [inner_zero_right] using hle
  have hkkt : ∃ (u : Fin 1 → ℝ) (v : Fin 1 → ℝ), negNormSqForm.IsKKTMultipliers 0 u v := by
    refine ⟨fun _ ↦ 0, fun _ ↦ -1, (negNormSqForm.isKKTMultipliers_iff).2
      ⟨fun _ ↦ le_rfl, fun _ ↦ by simp, ?_⟩⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hg0, hh0]
    simp
  have hnot_uop : ¬ IsMinOn negNormSqFun Set.univ
      (fstLp (0 : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))) := by
    intro hmin
    have hle := hmin (mem_univ (EuclideanSpace.single 0 (1 : ℝ)))
    simp [negNormSqFun_def] at hle
  have hnot_cnp : ¬ IsMinOn negNormSqForm.g negNormSqForm.feasibleSet 0 := by
    intro hmin
    exact hnot_uop (negNormSqForm.isMinOn_feasibleSet_mem_exactSet hrep hmem.1 hmin).2
  exact ⟨negNormSqForm, negNormSqFun, 0, 0, hrep, hdiff, hmem, hcnp0, by simp, hkkt,
    hnot_uop, hnot_cnp⟩

/-- Concrete nonconvex and non-Lipschitz objective `x ↦ |x₀ * x₁| ^ (1 / 3) + x₀² + x₁²` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ex5Fun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |x 0 * x 1| ^ ((1 : ℝ) / 3) + x 0 ^ 2 + x 1 ^ 2

theorem ex5Fun_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex5Fun x = |x 0 * x 1| ^ ((1 : ℝ) / 3) + x 0 ^ 2 + x 1 ^ 2 := rfl

/-- Joint Euclidean product space `WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))`
for `ex5Form`. -/
abbrev Ex5Space := WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 4))

private noncomputable def ex5X (k : Fin 2) : Ex5Space →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) k) ∘L fstLpCLM

private noncomputable def ex5Y (k : Fin 4) : Ex5Space →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) k) ∘L sndLpCLM

/-- Concrete convertible nonconvex form for `ex5Fun` on `EuclideanSpace ℝ (Fin 2)` with four
auxiliary variables `y : EuclideanSpace ℝ (Fin 4)`, one inequality constraint `-y₃ ≤ 0`, and four
equality constraints encoding `y₁ = x₀² + x₁²`, `y₀ = x₀ x₁`, `y₂ = y₀²`, and `y₃⁶ = y₂`. -/
noncomputable def ex5Form :
    ConvertibleForm (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 4)) 1 4 where
  g z := sndLp z 3 + fstLp z 0 ^ 2 + fstLp z 1 ^ 2
  gIneq _ z := -sndLp z 3
  hEq j z := match j with
    | 0 => (1 / 2 : ℝ) * (fstLp z 0 + fstLp z 1) ^ 2 - sndLp z 0 - (1 / 2 : ℝ) * sndLp z 1
    | 1 => fstLp z 0 ^ 2 + fstLp z 1 ^ 2 - sndLp z 1
    | 2 => sndLp z 0 ^ 2 - sndLp z 2
    | 3 => sndLp z 3 ^ 6 - sndLp z 2

theorem ex5Form_g (z : Ex5Space) :
    ex5Form.g z = sndLp z 3 + fstLp z 0 ^ 2 + fstLp z 1 ^ 2 := rfl

theorem ex5Form_gIneq (i : Fin 1) (z : Ex5Space) :
    ex5Form.gIneq i z = -sndLp z 3 := rfl

theorem ex5Form_hEq_zero (z : Ex5Space) :
    ex5Form.hEq 0 z =
      (1 / 2 : ℝ) * (fstLp z 0 + fstLp z 1) ^ 2 - sndLp z 0 - (1 / 2 : ℝ) * sndLp z 1 := rfl

theorem ex5Form_hEq_one (z : Ex5Space) :
    ex5Form.hEq 1 z = fstLp z 0 ^ 2 + fstLp z 1 ^ 2 - sndLp z 1 := rfl

theorem ex5Form_hEq_two (z : Ex5Space) :
    ex5Form.hEq 2 z = sndLp z 0 ^ 2 - sndLp z 2 := rfl

theorem ex5Form_hEq_three (z : Ex5Space) :
    ex5Form.hEq 3 z = sndLp z 3 ^ 6 - sndLp z 2 := rfl

private lemma convexOn_univ_clm_pow {n : ℕ} (hn : Even n) (L : Ex5Space →L[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun z ↦ (L z) ^ n) :=
  (hn.convexOn_pow).comp_linearMap L.toLinearMap

private lemma convexOn_univ_clm (L : Ex5Space →L[ℝ] ℝ) : ConvexOn ℝ Set.univ (fun z ↦ L z) :=
  L.toLinearMap.convexOn convex_univ

private lemma ex5Form_isConvex : ex5Form.IsConvex := by
  refine (ex5Form.isConvex_iff).2 ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · have h1 := (convexOn_univ_clm (ex5Y 3)).add
      (convexOn_univ_clm_pow (by decide : Even 2) (ex5X 0))
    have h2 := h1.add (convexOn_univ_clm_pow (by decide : Even 2) (ex5X 1))
    exact h2.congr fun z _ ↦ by simp [ex5X, ex5Y]; rfl
  · exact (convexOn_univ_clm (-ex5Y 3)).congr fun z _ ↦ by
      simp [ex5Y]; rfl
  · fin_cases j
    · have hsq : ConvexOn ℝ Set.univ (fun z ↦ (1 / 2 : ℝ) * (ex5X 0 z + ex5X 1 z) ^ 2) :=
        (convexOn_univ_clm_pow (by decide : Even 2) (ex5X 0 + ex5X 1)).smul (by norm_num)
      have hlin := convexOn_univ_clm (-ex5Y 0 - (1 / 2 : ℝ) • ex5Y 1)
      exact (hsq.add hlin).congr fun z _ ↦ by
        change _ = ex5Form.hEq 0 z
        rw [ex5Form_hEq_zero]
        simp [ex5X, ex5Y]; ring
    · have h1 := (convexOn_univ_clm_pow (by decide : Even 2) (ex5X 0)).add
        (convexOn_univ_clm_pow (by decide : Even 2) (ex5X 1))
      exact (h1.add (convexOn_univ_clm (-ex5Y 1))).congr fun z _ ↦ by
        change _ = ex5Form.hEq 1 z
        rw [ex5Form_hEq_one]
        simp [ex5X, ex5Y]; ring
    · exact ((convexOn_univ_clm_pow (by decide : Even 2) (ex5Y 0)).add
        (convexOn_univ_clm (-ex5Y 2))).congr fun z _ ↦ by
        change _ = ex5Form.hEq 2 z
        rw [ex5Form_hEq_two]
        simp [ex5Y]; ring
    · exact ((convexOn_univ_clm_pow (by decide : Even 6) (ex5Y 3)).add
        (convexOn_univ_clm (-ex5Y 2))).congr fun z _ ↦ by
        change _ = ex5Form.hEq 3 z
        rw [ex5Form_hEq_three]
        simp [ex5Y]; ring

private lemma mem_feasibleSet_ex5Form_eq {z : Ex5Space} (hz : z ∈ ex5Form.feasibleSet) :
    sndLp z 3 = |fstLp z 0 * fstLp z 1| ^ ((1 : ℝ) / 3) := by
  have hz' := (ex5Form.mem_feasibleSet_iff).1 hz
  have hy3_nn : 0 ≤ sndLp z 3 := by
    have := hz'.1 0
    rw [ex5Form_gIneq] at this
    linarith
  have hh0 : (1 / 2 : ℝ) * (fstLp z 0 + fstLp z 1) ^ 2 - sndLp z 0 -
      (1 / 2 : ℝ) * sndLp z 1 = 0 := by
    rw [← ex5Form_hEq_zero]; exact hz'.2 0
  have hh1 : fstLp z 0 ^ 2 + fstLp z 1 ^ 2 - sndLp z 1 = 0 := by
    rw [← ex5Form_hEq_one]; exact hz'.2 1
  have hh2 : sndLp z 0 ^ 2 - sndLp z 2 = 0 := by
    rw [← ex5Form_hEq_two]; exact hz'.2 2
  have hh3 : sndLp z 3 ^ 6 - sndLp z 2 = 0 := by
    rw [← ex5Form_hEq_three]; exact hz'.2 3
  have hy0 : sndLp z 0 = fstLp z 0 * fstLp z 1 := by linarith
  have hy3_pow6 : sndLp z 3 ^ 6 = (fstLp z 0 * fstLp z 1) ^ 2 := by
    rw [show sndLp z 3 ^ 6 = sndLp z 2 by linarith, show sndLp z 2 = sndLp z 0 ^ 2 by linarith,
      hy0]
  have hrpow_nn : 0 ≤ |fstLp z 0 * fstLp z 1| ^ ((1 : ℝ) / 3) := by positivity
  have hrpow_pow6 :
      (|fstLp z 0 * fstLp z 1| ^ ((1 : ℝ) / 3)) ^ 6 = (fstLp z 0 * fstLp z 1) ^ 2 := by
    rw [← Real.rpow_natCast (|fstLp z 0 * fstLp z 1| ^ ((1 : ℝ) / 3)) 6,
      ← Real.rpow_mul (abs_nonneg _), show ((1 : ℝ) / 3) * (6 : ℕ) = 2 by norm_num,
      Real.rpow_two, sq_abs]
  have heq_pow : sndLp z 3 ^ 6 = (|fstLp z 0 * fstLp z 1| ^ ((1 : ℝ) / 3)) ^ 6 :=
    hy3_pow6.trans hrpow_pow6.symm
  exact (pow_left_inj₀ hy3_nn hrpow_nn (by norm_num : 6 ≠ 0)).1 heq_pow

/-- `ex5Form` is an exact convertible form for `ex5Fun`. -/
theorem ex5Form_isExact : ex5Form.IsExact ex5Fun := by
  refine (ex5Form.isExact_iff ex5Fun).2 ⟨(ex5Form.represents_iff ex5Fun).2
    ⟨ex5Form_isConvex, fun x ↦ ?_⟩, fun z hz ↦ ?_⟩
  · let yBar : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2
      ![x 0 * x 1, x 0 ^ 2 + x 1 ^ 2, (x 0 * x 1) ^ 2, |x 0 * x 1| ^ ((1 : ℝ) / 3)]
    have hyBar0 : yBar 0 = x 0 * x 1 := rfl
    have hyBar1 : yBar 1 = x 0 ^ 2 + x 1 ^ 2 := rfl
    have hyBar2 : yBar 2 = (x 0 * x 1) ^ 2 := rfl
    have hyBar3 : yBar 3 = |x 0 * x 1| ^ ((1 : ℝ) / 3) := rfl
    have hyBar_feas : pairLp x yBar ∈ ex5Form.feasibleSet := by
      refine (ex5Form.mem_feasibleSet_iff).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [ex5Form_gIneq, sndLp_pairLp, hyBar3]
        linarith [show (0 : ℝ) ≤ |x 0 * x 1| ^ ((1 : ℝ) / 3) by positivity]
      · match j with
        | 0 =>
          rw [ex5Form_hEq_zero, fstLp_pairLp, sndLp_pairLp, hyBar0, hyBar1]
          ring
        | 1 =>
          rw [ex5Form_hEq_one, fstLp_pairLp, sndLp_pairLp, hyBar1]
          ring
        | 2 =>
          rw [ex5Form_hEq_two, sndLp_pairLp, hyBar0, hyBar2]
          ring
        | 3 =>
          rw [ex5Form_hEq_three, sndLp_pairLp, hyBar3, hyBar2, ← Real.rpow_natCast,
            ← Real.rpow_mul (abs_nonneg _), show ((1 : ℝ) / 3) * (6 : ℕ) = 2 by norm_num,
            Real.rpow_two, sq_abs, sub_self]
    have hfx : ex5Fun x = ex5Form.g (pairLp x yBar) := by
      rw [ex5Fun_def, ex5Form_g, fstLp_pairLp, sndLp_pairLp, hyBar3]
    refine ⟨yBar, hyBar_feas, hfx, fun y hy ↦ ?_⟩
    have hy_eq := mem_feasibleSet_ex5Form_eq ((ex5Form.mem_fiberSet_iff).1 hy)
    rw [fstLp_pairLp, sndLp_pairLp] at hy_eq
    rw [← hfx, ex5Fun_def, ex5Form_g, fstLp_pairLp, sndLp_pairLp, hy_eq]
  · rw [ex5Form_g, ex5Fun_def, mem_feasibleSet_ex5Form_eq hz]

/-- `ex5Form` is globally differentiable. -/
theorem ex5Form_isDifferentiable : ex5Form.IsDifferentiable := by
  refine (ex5Form.isDifferentiable_iff).2 ⟨ex5Form_isConvex, Nat.one_pos, ?_, fun i ↦ ?_,
    fun j ↦ ?_⟩
  · have hg : ex5Form.g = fun z ↦ ex5Y 3 z + (ex5X 0 z) ^ 2 + (ex5X 1 z) ^ 2 := by
      ext z; simp [ex5X, ex5Y]; rfl
    rw [hg]
    exact ((ex5Y 3).differentiable.add ((ex5X 0).differentiable.pow 2)).add
      ((ex5X 1).differentiable.pow 2)
  · have hgI : ex5Form.gIneq i = fun z ↦ -(ex5Y 3 z) := by
      ext z; simp [ex5Y]; rfl
    rw [hgI]
    exact (ex5Y 3).differentiable.neg
  · match j with
    | 0 =>
      have hh0 : ex5Form.hEq 0 = fun z ↦
          (1 / 2 : ℝ) * (ex5X 0 z + ex5X 1 z) ^ 2 - ex5Y 0 z - (1 / 2 : ℝ) * ex5Y 1 z := by
        ext z; rw [ex5Form_hEq_zero]; simp [ex5X, ex5Y]
      rw [hh0]
      exact (((((ex5X 0).differentiable.add (ex5X 1).differentiable).pow 2).const_mul _).sub
        (ex5Y 0).differentiable).sub ((ex5Y 1).differentiable.const_mul _)
    | 1 =>
      have hh1 : ex5Form.hEq 1 =
          fun z ↦ (ex5X 0 z) ^ 2 + (ex5X 1 z) ^ 2 - ex5Y 1 z := by
        ext z; rw [ex5Form_hEq_one]; simp [ex5X, ex5Y]
      rw [hh1]
      exact (((ex5X 0).differentiable.pow 2).add ((ex5X 1).differentiable.pow 2)).sub
        (ex5Y 1).differentiable
    | 2 =>
      have hh2 : ex5Form.hEq 2 = fun z ↦ (ex5Y 0 z) ^ 2 - ex5Y 2 z := by
        ext z; rw [ex5Form_hEq_two]; simp [ex5Y]
      rw [hh2]
      exact ((ex5Y 0).differentiable.pow 2).sub (ex5Y 2).differentiable
    | 3 =>
      have hh3 : ex5Form.hEq 3 = fun z ↦ (ex5Y 3 z) ^ 6 - ex5Y 2 z := by
        ext z; rw [ex5Form_hEq_three]; simp [ex5Y]
      rw [hh3]
      exact ((ex5Y 3).differentiable.pow 6).sub (ex5Y 2).differentiable

/-- `ex5Fun` is not convex on `Set.univ`. -/
theorem ex5Fun_not_convexOn : ¬ ConvexOn ℝ Set.univ ex5Fun := by
  intro hconv
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let xm : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = xm := by
    ext k; fin_cases k <;> simp [x₁, x₂, xm, EuclideanSpace.single]
  have hle := hconv.2 (mem_univ x₁) (mem_univ x₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hle
  have hx1 : ex5Fun x₁ = 1 := by simp [ex5Fun_def, x₁, EuclideanSpace.single]
  have hx2 : ex5Fun x₂ = 1 := by simp [ex5Fun_def, x₂, EuclideanSpace.single]
  have hxm0 : xm 0 = 1 / 2 := rfl
  have hxm1 : xm 1 = 1 / 2 := rfl
  have hm : ex5Fun xm = (1 / 4 : ℝ) ^ ((1 : ℝ) / 3) + 1 / 2 := by
    rw [ex5Fun_def, hxm0, hxm1]
    norm_num
    ring
  rw [hx1, hx2, hm] at hle
  simp only [smul_eq_mul] at hle
  have hpow : (1 / 2 : ℝ) < (1 / 4 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hlt : ((1 / 2 : ℝ) ^ 3 : ℝ) < (((1 / 4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast ((1 / 4 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    by_contra! hle'
    have := pow_le_pow_left₀ (by positivity) hle' 3
    linarith
  linarith

private lemma hasGradientAt_ex5Form_g :
    HasGradientAt ex5Form.g
      (pairLp (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 3 1)) 0 := by
  have hg : ex5Form.g = fun z ↦ ex5Y 3 z + (ex5X 0 z) ^ 2 + (ex5X 1 z) ^ 2 := by
    ext z; simp [ex5X, ex5Y]; rfl
  rw [hg, hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun z ↦ (ex5X 0 z) ^ 2)
      (0 : StrongDual ℝ Ex5Space) 0 := by
    simpa [ex5X] using ((ex5X 0).hasFDerivAt (x := (0 : Ex5Space))).pow 2
  have h1 : HasFDerivAt (fun z ↦ (ex5X 1 z) ^ 2)
      (0 : StrongDual ℝ Ex5Space) 0 := by
    simpa [ex5X] using ((ex5X 1).hasFDerivAt (x := (0 : Ex5Space))).pow 2
  have hsum := (((ex5Y 3).hasFDerivAt (x := (0 : Ex5Space))).add h0).add h1
  have heq : InnerProductSpace.toDual ℝ Ex5Space
      (pairLp (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 3 1)) =
      ex5Y 3 + 0 + 0 := by
    ext d
    simp only [InnerProductSpace.toDual_apply_apply, add_zero, ex5Y,
      ContinuousLinearMap.coe_comp, Function.comp_apply, sndLpCLM_apply, PiLp.proj_apply]
    rw [← pairLp_fstLp_sndLp d, inner_pairLp, inner_zero_left, zero_add,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul, sndLp_pairLp]
  rw [heq]
  exact hsum

private lemma hasGradientAt_ex5Form_gIneq :
    HasGradientAt (ex5Form.gIneq 0)
      (pairLp (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 3 (-1))) 0 := by
  have hgI : ex5Form.gIneq 0 = ⇑(-ex5Y 3) := by
    ext z; simp [ex5Y]; rfl
  rw [hgI]
  refine hasGradientAt_of_clm (-ex5Y 3) _ (fun d ↦ ?_) 0
  simp only [neg_apply, ex5Y, ContinuousLinearMap.coe_comp, Function.comp_apply, sndLpCLM_apply,
    PiLp.proj_apply]
  rw [← pairLp_fstLp_sndLp d, inner_pairLp, inner_zero_left, zero_add,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, sndLp_pairLp]
  ring

/-- Global optimality at `0` for `ex5Form` and `ex5Fun` together with explicit nonnegative KKT
multipliers `u = fun _ ↦ 1` and `v = fun _ ↦ 0` obtained via the linearized program at `0`. -/
theorem ex5_global_min_and_kkt :
    (0 : Ex5Space) ∈ ex5Form.exactSet ex5Fun ∧
      ex5Form.IsLinProgramOptimal 0 0 ∧
      0 ≤ ⟪gradient ex5Form.g 0, 0⟫ ∧
      IsMinOn ex5Form.g ex5Form.feasibleSet 0 ∧
      IsMinOn ex5Fun Set.univ 0 ∧
      ((∀ _ : Fin 1, 0 ≤ (1 : ℝ)) ∧ (∀ _ : Fin 4, (0 : ℝ) ≤ 0) ∧
        (∀ i : Fin 1, (1 : ℝ) * ex5Form.gIneq i 0 = 0) ∧
        gradient ex5Form.g 0 + (∑ i : Fin 1, (1 : ℝ) • gradient (ex5Form.gIneq i) 0) +
          (∑ j : Fin 4, (0 : ℝ) • gradient (ex5Form.hEq j) 0) = 0) := by
  have hmem : (0 : Ex5Space) ∈ ex5Form.exactSet ex5Fun := by
    refine ⟨(ex5Form.mem_feasibleSet_iff).2 ⟨fun _ ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · simp [ex5Form_gIneq]
    · match j with
      | 0 => rw [ex5Form_hEq_zero]; simp
      | 1 => rw [ex5Form_hEq_one]; simp
      | 2 => rw [ex5Form_hEq_two]; simp
      | 3 => rw [ex5Form_hEq_three]; simp
    · rw [ex5Form_g, ex5Fun_def]; simp
  have hg0 := hasGradientAt_ex5Form_g.gradient
  have hgI0 := hasGradientAt_ex5Form_gIneq.gradient
  have hlp : ex5Form.IsLinProgramOptimal 0 0 := by
    refine (ex5Form.isLinProgramOptimal_iff).2
      ⟨ConvertibleForm.zero_mem_linDirectionCone hmem.1, fun d hd ↦ ?_⟩
    have hd' := (ex5Form.mem_linDirectionCone_iff).1 hd
    have h0 := hd'.1 0
    rw [ex5Form_gIneq, sndLp_zero, PiLp.zero_apply, neg_zero, zero_add, hgI0,
      ← pairLp_fstLp_sndLp d, inner_pairLp, inner_zero_left, zero_add,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial] at h0
    have hobj : 0 ≤ ⟪gradient ex5Form.g 0, d⟫ := by
      rw [hg0, ← pairLp_fstLp_sndLp d, inner_pairLp, inner_zero_left, zero_add,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
      linarith
    simpa [inner_zero_right] using hobj
  have hthm1 := ConvertibleForm.isMinOn_and_exists_kkt_of_isLinProgramOptimal
    ex5Form_isExact.represents ex5Form_isDifferentiable hmem hlp (by simp)
  have hstat : gradient ex5Form.g 0 + (∑ i : Fin 1, (1 : ℝ) • gradient (ex5Form.gIneq i) 0) +
      (∑ j : Fin 4, (0 : ℝ) • gradient (ex5Form.hEq j) 0) = 0 := by
    rw [Fin.sum_univ_one, hg0, hgI0]
    simp only [one_smul, zero_smul, Finset.sum_const_zero, add_zero]
    rw [pairLp_add, add_zero]
    have hsing : (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) +
        EuclideanSpace.single (3 : Fin 4) (-1 : ℝ) = 0 := by
      ext k; fin_cases k <;> simp [EuclideanSpace.single]
    rw [hsing, pairLp_zero]
  refine ⟨hmem, hlp, by simp, hthm1.1, ?_, fun _ ↦ zero_le_one, fun _ ↦ le_rfl,
    fun i ↦ by fin_cases i; rw [ex5Form_gIneq]; simp, hstat⟩
  simpa [fstLp_zero] using hthm1.2.1

end CounterexampleAndExample5

end Papers.arxiv_2201_04264
