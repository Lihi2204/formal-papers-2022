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
public import Mathlib.Data.EReal.Operations
public import «Papers».arxiv_2201_04264.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Lagrangian Duality and Exact Augmented Lagrangian Penalties for Convertible Nonconvex Programs

Lagrangian duality, saddle-point characterizations, and exact quadratic augmented Lagrangian
penalties for convertible nonconvex optimization `(CNP)` on real Hilbert product spaces
`WithLp 2 (E × F)`.

## Main declarations

- **Lagrangians, dual functions, saddle points, and augmented Lagrangians**:
  `ConvertibleForm.lagrangian`, `ConvertibleForm.lagrangianPlus`, `ConvertibleForm.dualFun`,
  `ConvertibleForm.dualFunPlus`, `ConvertibleForm.IsSaddlePoint`,
  `ConvertibleForm.IsSaddlePointPlus`, `ConvertibleForm.augLagrangian`,
  `ConvertibleForm.augLagrangianPlus`.
- **Agreement, concavity, and weak duality**: `ConvertibleForm.lagrangian_and_dualFun_eq_plus`,
  `ConvertibleForm.IsSaddlePoint.isSaddlePointPlus`, `ConvertibleForm.dualFun_concave_ereal`,
  `ConvertibleForm.dualFunPlus_concave_ereal`, `ConvertibleForm.concaveOn_toReal_dualFun`,
  `ConvertibleForm.concaveOn_toReal_dualFunPlus`, `ConvertibleForm.weakDuality_lagrangian`,
  `ConvertibleForm.weakDuality_feasible`, `ConvertibleForm.weakDuality_lagrangianPlus`,
  `ConvertibleForm.weakDuality_feasiblePlus`.
- **Strong duality**: `ConvertibleForm.gradient_lagrangian_eq`,
  `ConvertibleForm.gradient_lagrangianPlus_eq`, `ConvertibleForm.strongDuality_lagrangian_gradient`,
  `ConvertibleForm.strongDuality_of_g_eq_dualFun`, `ConvertibleForm.strongDuality_isMinOn_uop`,
  `ConvertibleForm.strongDualityPlus_gradient_iff`, `ConvertibleForm.strongDualityPlus_kkt_iff`,
  `ConvertibleForm.strongDualityPlus_optimality`.
- **Saddle-point characterizations and exact augmented Lagrangian penalties**:
  `ConvertibleForm.corollary4_i`, `ConvertibleForm.corollary4_ii`,
  `ConvertibleForm.isSaddlePoint_mp`, `ConvertibleForm.isSaddlePointPlus_mp`,
  `ConvertibleForm.isSaddlePoint_iff_lagrangian_eq_dualFun`,
  `ConvertibleForm.isSaddlePointPlus_iff_lagrangianPlus_eq_dualFunPlus`,
  `ConvertibleForm.isSaddlePoint_iff_g_eq_dualFun`,
  `ConvertibleForm.isSaddlePointPlus_iff_g_eq_dualFunPlus`,
  `ConvertibleForm.isMinOn_augLagrangian_of_eq_dualFun`,
  `ConvertibleForm.gradient_lagrangianPlus_eq_zero_iff_isMinOn_augLagrangianPlus`.

## Source correspondence

Anchored to Section 4 (lines 624–828) of `CNP2_arXiv.tex`
(`arXiv:2201.04264v1`):

- Lagrangians `\eqref{eq:d16}`, `\eqref{eq:d18}`, extended-real dual functions `\eqref{eq:d17}`,
  `\eqref{eq:d19}`, saddle points `\eqref{eq:d20}`, `\eqref{eq:d21}`, and augmented Lagrangians
  `\eqref{eq:d26}`, `\eqref{eq:d27}` correspond to `lagrangian`, `lagrangianPlus`, `dualFun`,
  `dualFunPlus`, `IsSaddlePoint`, `IsSaddlePointPlus`, `augLagrangian`, `augLagrangianPlus`.
- Proposition 2 (lines 665–668): `lagrangian_and_dualFun_eq_plus`.
- Proposition 3 (lines 669–671): `IsSaddlePoint.isSaddlePointPlus`.
- Concavity of `θ` and `θ_+` (lines 678, 684): `dualFun_concave_ereal`,
  `dualFunPlus_concave_ereal`, `concaveOn_toReal_dualFun`, `concaveOn_toReal_dualFunPlus`.
- Proposition 4 (lines 686–694): `weakDuality_lagrangian`, `weakDuality_feasible`,
  `weakDuality_lagrangianPlus`, `weakDuality_feasiblePlus`.
- Theorem 7 (`\eqref{eq:d22}`–`\eqref{eq:d25}`, lines 698–722):
  `strongDuality_lagrangian_gradient`, `strongDuality_of_g_eq_dualFun`,
  `strongDuality_isMinOn_uop`, `strongDualityPlus_gradient_iff`, `strongDualityPlus_kkt_iff`,
  `strongDualityPlus_optimality`.
- Corollary 3 (lines 749–754): repaired `corollary4_i`, `corollary4_ii` (counterexample in
  `DualityExamples.lean`).
- Proposition 5 (lines 756–768): forward directions `isSaddlePoint_mp`, `isSaddlePointPlus_mp`,
  repaired `isSaddlePoint_iff_lagrangian_eq_dualFun`,
  `isSaddlePointPlus_iff_lagrangianPlus_eq_dualFunPlus`, and parts `(ii)` and `(iv)`
  `isSaddlePoint_iff_g_eq_dualFun`, `isSaddlePointPlus_iff_g_eq_dualFunPlus` (counterexample in
  `DualityExamples.lean`).
- Theorem 8 (lines 790–795): `isMinOn_augLagrangian_of_eq_dualFun`,
  `gradient_lagrangianPlus_eq_zero_iff_isMinOn_augLagrangianPlus`.

## Formalization notes

Two statement discrepancies in `arXiv:2201.04264v1` are repaired here and witnessed by compiling
counterexamples on nonconvex forms in `Papers/arxiv_2201_04264/DualityExamples.lean`:

1. **Corollary 3 (lines 749–754)**: Only complementary slackness `\eqref{eq:d23}` is cited,
   omitting gradient stationarity `\eqref{eq:d22}` (`∇ L = 0`); repaired in `corollary4_i` and
   `corollary4_ii` by adding differentiability and `∇ L = 0`.
2. **Proposition 5(i), (iii) (lines 757–759, 763–765)**: Minimizing `L(·; u*, v*)` (resp. `L_+`)
   at `z*` does not ensure `L(z*; u, v) ≤ L(z*; u*, v*)` for all dual multipliers without primal
   feasibility and complementary slackness; repaired in `isSaddlePoint_iff_lagrangian_eq_dualFun`
   and `isSaddlePointPlus_iff_lagrangianPlus_eq_dualFunPlus`.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2201_04264

namespace ConvertibleForm

/-! ### Lagrangian, dual functions, saddle points, and augmented Lagrangians -/

section Definitions

variable {E F : Type*} {s r : ℕ} (form : ConvertibleForm E F s r)

/-- Standard Lagrangian `L(z; u, v) = g(z) + ∑ i, uᵢ gᵢ(z) + ∑ j, vⱼ hⱼ(z)`. -/
def lagrangian (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ) : ℝ :=
  form.g z + (∑ i, u i * form.gIneq i z) + (∑ j, v j * form.hEq j z)

theorem lagrangian_def :
    form.lagrangian = fun z u v ↦
      form.g z + (∑ i, u i * form.gIneq i z) + (∑ j, v j * form.hEq j z) := rfl

@[simp, grind =] theorem lagrangian_apply (z : WithLp 2 (E × F)) (u : Fin s → ℝ)
    (v : Fin r → ℝ) :
    form.lagrangian z u v =
      form.g z + (∑ i, u i * form.gIneq i z) + (∑ j, v j * form.hEq j z) := rfl

/-- Nonnegative-multiplier Lagrangian `L_+(z; u, v) = g(z) + ∑ i, uᵢ gᵢ(z) + ∑ j, vⱼ hⱼ(z)`. -/
def lagrangianPlus (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ) : ℝ :=
  form.g z + (∑ i, u i * form.gIneq i z) + (∑ j, v j * form.hEq j z)

theorem lagrangianPlus_def :
    form.lagrangianPlus = fun z u v ↦
      form.g z + (∑ i, u i * form.gIneq i z) + (∑ j, v j * form.hEq j z) := rfl

@[simp, grind =] theorem lagrangianPlus_apply (z : WithLp 2 (E × F)) (u : Fin s → ℝ)
    (v : Fin r → ℝ) :
    form.lagrangianPlus z u v =
      form.g z + (∑ i, u i * form.gIneq i z) + (∑ j, v j * form.hEq j z) := rfl

/-- Extended-real dual function `θ(u, v) = inf_z L(z; u, v)` taking values in `EReal` so that
unbounded-below Lagrangians evaluate to `⊥`. -/
noncomputable def dualFun (u : Fin s → ℝ) (v : Fin r → ℝ) : EReal :=
  sInf (Set.range fun z : WithLp 2 (E × F) ↦ (form.lagrangian z u v : EReal))

theorem dualFun_def :
    form.dualFun = fun u v ↦
      sInf (Set.range fun z : WithLp 2 (E × F) ↦ (form.lagrangian z u v : EReal)) := rfl

theorem dualFun_apply (u : Fin s → ℝ) (v : Fin r → ℝ) :
    form.dualFun u v =
      sInf (Set.range fun z : WithLp 2 (E × F) ↦ (form.lagrangian z u v : EReal)) := rfl

/-- Extended-real dual function `θ_+(u, v) = inf_z L_+(z; u, v)` taking values in `EReal`. -/
noncomputable def dualFunPlus (u : Fin s → ℝ) (v : Fin r → ℝ) : EReal :=
  sInf (Set.range fun z : WithLp 2 (E × F) ↦ (form.lagrangianPlus z u v : EReal))

theorem dualFunPlus_def :
    form.dualFunPlus = fun u v ↦
      sInf (Set.range fun z : WithLp 2 (E × F) ↦ (form.lagrangianPlus z u v : EReal)) := rfl

theorem dualFunPlus_apply (u : Fin s → ℝ) (v : Fin r → ℝ) :
    form.dualFunPlus u v =
      sInf (Set.range fun z : WithLp 2 (E × F) ↦ (form.lagrangianPlus z u v : EReal)) := rfl

/-- Saddle point of `L`: `0 ≤ u*`, `L(z*; u, v) ≤ L(z*; u*, v*)` for all `0 ≤ u` and `v`, and
`L(z*; u*, v*) ≤ L(z; u*, v*)` for all `z`. -/
def IsSaddlePoint (zStar : WithLp 2 (E × F)) (uStar : Fin s → ℝ) (vStar : Fin r → ℝ) : Prop :=
  (∀ i, 0 ≤ uStar i) ∧
    (∀ u : Fin s → ℝ, (∀ i, 0 ≤ u i) → ∀ v : Fin r → ℝ,
      form.lagrangian zStar u v ≤ form.lagrangian zStar uStar vStar) ∧
    (∀ z : WithLp 2 (E × F), form.lagrangian zStar uStar vStar ≤ form.lagrangian z uStar vStar)

theorem isSaddlePoint_def (zStar : WithLp 2 (E × F)) (uStar : Fin s → ℝ) (vStar : Fin r → ℝ) :
    form.IsSaddlePoint zStar uStar vStar = ((∀ i, 0 ≤ uStar i) ∧
      (∀ u : Fin s → ℝ, (∀ i, 0 ≤ u i) → ∀ v : Fin r → ℝ,
        form.lagrangian zStar u v ≤ form.lagrangian zStar uStar vStar) ∧
      (∀ z : WithLp 2 (E × F),
        form.lagrangian zStar uStar vStar ≤ form.lagrangian z uStar vStar)) := rfl

@[simp, grind =] theorem isSaddlePoint_iff {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ}
    {vStar : Fin r → ℝ} :
    form.IsSaddlePoint zStar uStar vStar ↔ (∀ i, 0 ≤ uStar i) ∧
      (∀ u : Fin s → ℝ, (∀ i, 0 ≤ u i) → ∀ v : Fin r → ℝ,
        form.lagrangian zStar u v ≤ form.lagrangian zStar uStar vStar) ∧
      (∀ z : WithLp 2 (E × F),
        form.lagrangian zStar uStar vStar ≤ form.lagrangian z uStar vStar) := Iff.rfl

/-- Saddle point of `L_+`: `0 ≤ u*`, `0 ≤ v*`, `L_+(z*; u, v) ≤ L_+(z*; u*, v*)` for all
`0 ≤ u, 0 ≤ v`, and `L_+(z*; u*, v*) ≤ L_+(z; u*, v*)` for all `z`. -/
def IsSaddlePointPlus (zStar : WithLp 2 (E × F)) (uStar : Fin s → ℝ) (vStar : Fin r → ℝ) : Prop :=
  (∀ i, 0 ≤ uStar i) ∧ (∀ j, 0 ≤ vStar j) ∧
    (∀ u : Fin s → ℝ, (∀ i, 0 ≤ u i) → ∀ v : Fin r → ℝ, (∀ j, 0 ≤ v j) →
      form.lagrangianPlus zStar u v ≤ form.lagrangianPlus zStar uStar vStar) ∧
    (∀ z : WithLp 2 (E × F),
      form.lagrangianPlus zStar uStar vStar ≤ form.lagrangianPlus z uStar vStar)

theorem isSaddlePointPlus_def (zStar : WithLp 2 (E × F)) (uStar : Fin s → ℝ)
    (vStar : Fin r → ℝ) :
    form.IsSaddlePointPlus zStar uStar vStar = ((∀ i, 0 ≤ uStar i) ∧ (∀ j, 0 ≤ vStar j) ∧
      (∀ u : Fin s → ℝ, (∀ i, 0 ≤ u i) → ∀ v : Fin r → ℝ, (∀ j, 0 ≤ v j) →
        form.lagrangianPlus zStar u v ≤ form.lagrangianPlus zStar uStar vStar) ∧
      (∀ z : WithLp 2 (E × F),
        form.lagrangianPlus zStar uStar vStar ≤ form.lagrangianPlus z uStar vStar)) := rfl

@[simp, grind =] theorem isSaddlePointPlus_iff {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ}
    {vStar : Fin r → ℝ} :
    form.IsSaddlePointPlus zStar uStar vStar ↔ (∀ i, 0 ≤ uStar i) ∧ (∀ j, 0 ≤ vStar j) ∧
      (∀ u : Fin s → ℝ, (∀ i, 0 ≤ u i) → ∀ v : Fin r → ℝ, (∀ j, 0 ≤ v j) →
        form.lagrangianPlus zStar u v ≤ form.lagrangianPlus zStar uStar vStar) ∧
      (∀ z : WithLp 2 (E × F),
        form.lagrangianPlus zStar uStar vStar ≤ form.lagrangianPlus z uStar vStar) := Iff.rfl

/-- Augmented Lagrange penalty function `A(z; u, v, ρ)` with quadratic penalty parameter `ρ`. -/
def augLagrangian (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ) (ρ : ℝ) : ℝ :=
  form.lagrangian z u v + ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2 + ρ * ∑ j, (form.hEq j z) ^ 2

theorem augLagrangian_def :
    form.augLagrangian = fun z u v ρ ↦
      form.lagrangian z u v + ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2 +
        ρ * ∑ j, (form.hEq j z) ^ 2 := rfl

@[simp, grind =] theorem augLagrangian_apply (z : WithLp 2 (E × F)) (u : Fin s → ℝ)
    (v : Fin r → ℝ) (ρ : ℝ) :
    form.augLagrangian z u v ρ =
      form.lagrangian z u v + ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2 +
        ρ * ∑ j, (form.hEq j z) ^ 2 := rfl

/-- Nonnegative-multiplier augmented Lagrange penalty function `A_+(z; u, v, ρ)`. -/
def augLagrangianPlus (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ) (ρ : ℝ) : ℝ :=
  form.lagrangianPlus z u v + ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2 + ρ * ∑ j, (form.hEq j z) ^ 2

theorem augLagrangianPlus_def :
    form.augLagrangianPlus = fun z u v ρ ↦
      form.lagrangianPlus z u v + ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2 +
        ρ * ∑ j, (form.hEq j z) ^ 2 := rfl

@[simp, grind =] theorem augLagrangianPlus_apply (z : WithLp 2 (E × F)) (u : Fin s → ℝ)
    (v : Fin r → ℝ) (ρ : ℝ) :
    form.augLagrangianPlus z u v ρ =
      form.lagrangianPlus z u v + ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2 +
        ρ * ∑ j, (form.hEq j z) ^ 2 := rfl

variable {form}

@[simp, grind =] theorem le_dualFun_iff {a : EReal} {u : Fin s → ℝ} {v : Fin r → ℝ} :
    a ≤ form.dualFun u v ↔ ∀ z : WithLp 2 (E × F), a ≤ (form.lagrangian z u v : EReal) := by
  rw [dualFun_apply, le_sInf_iff]
  exact ⟨fun h z ↦ h _ ⟨z, rfl⟩, fun h _ ⟨z, hz⟩ ↦ hz ▸ h z⟩

@[simp, grind =] theorem le_dualFunPlus_iff {a : EReal} {u : Fin s → ℝ} {v : Fin r → ℝ} :
    a ≤ form.dualFunPlus u v ↔
      ∀ z : WithLp 2 (E × F), a ≤ (form.lagrangianPlus z u v : EReal) := by
  rw [dualFunPlus_apply, le_sInf_iff]
  exact ⟨fun h z ↦ h _ ⟨z, rfl⟩, fun h _ ⟨z, hz⟩ ↦ hz ▸ h z⟩

/-- For every `z`, the dual function value `θ(u, v)` is at most `(L(z; u, v) : EReal)`. -/
theorem dualFun_le_lagrangian (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ) :
    form.dualFun u v ≤ (form.lagrangian z u v : EReal) :=
  sInf_le ⟨z, rfl⟩

/-- For every `z`, the dual function value `θ_+(u, v)` is at most `(L_+(z; u, v) : EReal)`. -/
theorem dualFunPlus_le_lagrangianPlus (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ) :
    form.dualFunPlus u v ≤ (form.lagrangianPlus z u v : EReal) :=
  sInf_le ⟨z, rfl⟩

/-- Whenever `E` and `F` are nonempty, `θ(u, v) ≠ ⊤`. -/
theorem dualFun_ne_top [Nonempty E] [Nonempty F] (u : Fin s → ℝ) (v : Fin r → ℝ) :
    form.dualFun u v ≠ ⊤ := by
  let z : WithLp 2 (E × F) := pairLp (Classical.arbitrary E) (Classical.arbitrary F)
  exact ((form.dualFun_le_lagrangian z u v).trans_lt (EReal.coe_lt_top _)).ne

/-- Whenever `E` and `F` are nonempty, `θ_+(u, v) ≠ ⊤`. -/
theorem dualFunPlus_ne_top [Nonempty E] [Nonempty F] (u : Fin s → ℝ) (v : Fin r → ℝ) :
    form.dualFunPlus u v ≠ ⊤ := by
  let z : WithLp 2 (E × F) := pairLp (Classical.arbitrary E) (Classical.arbitrary F)
  exact ((form.dualFunPlus_le_lagrangianPlus z u v).trans_lt (EReal.coe_lt_top _)).ne

/-- Minimizing `L(·; u, v)` globally at `zStar` is equivalent to
`(L(zStar; u, v) : EReal) = θ(u, v)`. -/
theorem isMinOn_univ_iff_lagrangian_eq_dualFun {zStar : WithLp 2 (E × F)} {u : Fin s → ℝ}
    {v : Fin r → ℝ} :
    IsMinOn (fun z ↦ form.lagrangian z u v) Set.univ zStar ↔
      (form.lagrangian zStar u v : EReal) = form.dualFun u v := by
  refine ⟨fun h ↦ le_antisymm (form.le_dualFun_iff.2 fun z ↦ EReal.coe_le_coe (h (mem_univ z)))
    (form.dualFun_le_lagrangian zStar u v), fun h z _ ↦ ?_⟩
  exact EReal.coe_le_coe_iff.1 (h.symm ▸ form.dualFun_le_lagrangian z u v)

/-- Minimizing `L_+(·; u, v)` globally at `zStar` is equivalent to
`(L_+(zStar; u, v) : EReal) = θ_+(u, v)`. -/
theorem isMinOn_univ_iff_lagrangianPlus_eq_dualFunPlus {zStar : WithLp 2 (E × F)} {u : Fin s → ℝ}
    {v : Fin r → ℝ} :
    IsMinOn (fun z ↦ form.lagrangianPlus z u v) Set.univ zStar ↔
      (form.lagrangianPlus zStar u v : EReal) = form.dualFunPlus u v := by
  refine ⟨fun h ↦ le_antisymm
    (form.le_dualFunPlus_iff.2 fun z ↦ EReal.coe_le_coe (h (mem_univ z)))
    (form.dualFunPlus_le_lagrangianPlus zStar u v), fun h z _ ↦ ?_⟩
  exact EReal.coe_le_coe_iff.1 (h.symm ▸ form.dualFunPlus_le_lagrangianPlus z u v)

/-- At any feasible point `z`, `A(z; u, v, ρ)` reduces to `L(z; u, v)`. -/
theorem augLagrangian_of_mem_feasibleSet {z : WithLp 2 (E × F)} (hz : z ∈ form.feasibleSet)
    (u : Fin s → ℝ) (v : Fin r → ℝ) (ρ : ℝ) :
    form.augLagrangian z u v ρ = form.lagrangian z u v := by
  have hz' := (form.mem_feasibleSet_iff).1 hz
  have h1 : ∀ i, max (form.gIneq i z) 0 = 0 := fun i ↦ max_eq_right (hz'.1 i)
  have h2 : ∀ j, form.hEq j z = 0 := hz'.2
  simp [augLagrangian_apply, h1, h2]

/-- At any feasible point `z`, `A_+(z; u, v, ρ)` reduces to `L_+(z; u, v)`. -/
theorem augLagrangianPlus_of_mem_feasibleSet {z : WithLp 2 (E × F)} (hz : z ∈ form.feasibleSet)
    (u : Fin s → ℝ) (v : Fin r → ℝ) (ρ : ℝ) :
    form.augLagrangianPlus z u v ρ = form.lagrangianPlus z u v := by
  have hz' := (form.mem_feasibleSet_iff).1 hz
  have h1 : ∀ i, max (form.gIneq i z) 0 = 0 := fun i ↦ max_eq_right (hz'.1 i)
  have h2 : ∀ j, form.hEq j z = 0 := hz'.2
  simp [augLagrangianPlus_apply, h1, h2]

/-- For `0 ≤ ρ`, `L(z; u, v) ≤ A(z; u, v, ρ)`. -/
theorem lagrangian_le_augLagrangian (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : form.lagrangian z u v ≤ form.augLagrangian z u v ρ := by
  rw [augLagrangian_apply]
  have hp1 : 0 ≤ ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2 :=
    mul_nonneg hρ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hp2 : 0 ≤ ρ * ∑ j, (form.hEq j z) ^ 2 :=
    mul_nonneg hρ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- For `0 ≤ ρ`, `L_+(z; u, v) ≤ A_+(z; u, v, ρ)`. -/
theorem lagrangianPlus_le_augLagrangianPlus (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) : form.lagrangianPlus z u v ≤ form.augLagrangianPlus z u v ρ := by
  rw [augLagrangianPlus_apply]
  have hp1 : 0 ≤ ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2 :=
    mul_nonneg hρ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hp2 : 0 ≤ ρ * ∑ j, (form.hEq j z) ^ 2 :=
    mul_nonneg hρ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

end Definitions

/-! ### Agreement, concavity, and weak duality -/

section WeakDualityAndConcavity

variable {E F : Type*} {s r : ℕ} (form : ConvertibleForm E F s r)

/-- Pointwise agreement of `L` and `L_+` and equality of dual functions `θ` and `θ_+` for all
multipliers `(u, v)` (in particular on `0 ≤ u, 0 ≤ v`). -/
theorem lagrangian_and_dualFun_eq_plus (u : Fin s → ℝ) (v : Fin r → ℝ) :
    (∀ z : WithLp 2 (E × F), form.lagrangian z u v = form.lagrangianPlus z u v) ∧
      form.dualFun u v = form.dualFunPlus u v := by
  refine ⟨fun z ↦ ?_, ?_⟩
  · simp only [lagrangian_apply, lagrangianPlus_apply]
  · simp only [dualFun_apply, dualFunPlus_apply, lagrangian_apply, lagrangianPlus_apply]

variable {form}

/-- A saddle point of `L` whose equality multipliers satisfy `0 ≤ v*` is also a saddle point of
`L_+`. -/
theorem IsSaddlePoint.isSaddlePointPlus {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ}
    {vStar : Fin r → ℝ} (hs : form.IsSaddlePoint zStar uStar vStar) (hv : ∀ j, 0 ≤ vStar j) :
    form.IsSaddlePointPlus zStar uStar vStar := by
  rcases (form.isSaddlePoint_iff).1 hs with ⟨hu, hmax, hmin⟩
  refine (form.isSaddlePointPlus_iff).2 ⟨hu, hv, fun u hu' v _ ↦ ?_, fun z ↦ ?_⟩
  · simpa only [lagrangianPlus_apply, lagrangian_apply] using hmax u hu' v
  · simpa only [lagrangianPlus_apply, lagrangian_apply] using hmin z

private lemma lagrangian_affine_combo (z : WithLp 2 (E × F)) (u₁ u₂ : Fin s → ℝ)
    (v₁ v₂ : Fin r → ℝ) {a b : ℝ} (hab : a + b = 1) :
    form.lagrangian z (a • u₁ + b • u₂) (a • v₁ + b • v₂) =
      a * form.lagrangian z u₁ v₁ + b * form.lagrangian z u₂ v₂ := by
  simp only [lagrangian_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  calc
    form.g z + (a * ∑ i, u₁ i * form.gIneq i z + b * ∑ i, u₂ i * form.gIneq i z) +
        (a * ∑ j, v₁ j * form.hEq j z + b * ∑ j, v₂ j * form.hEq j z)
      = (a + b) * form.g z +
          (a * ∑ i, u₁ i * form.gIneq i z + b * ∑ i, u₂ i * form.gIneq i z) +
          (a * ∑ j, v₁ j * form.hEq j z + b * ∑ j, v₂ j * form.hEq j z) := by
        rw [hab, one_mul]
    _ = a * (form.g z + ∑ i, u₁ i * form.gIneq i z + ∑ j, v₁ j * form.hEq j z) +
          b * (form.g z + ∑ i, u₂ i * form.gIneq i z + ∑ j, v₂ j * form.hEq j z) := by ring

private lemma ereal_mul_le_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (hxy : x ≤ y) :
    (c : EReal) * x ≤ (c : EReal) * y := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp
  · exact mul_le_mul_of_nonneg_left hxy (EReal.coe_nonneg.2 hc)

/-- Extended-real concavity of the dual function `θ`: for `0 ≤ a, 0 ≤ b, a + b = 1`,
`a * θ(u₁, v₁) + b * θ(u₂, v₂) ≤ θ(a • u₁ + b • u₂, a • v₁ + b • v₂)` in `EReal`. -/
theorem dualFun_concave_ereal (u₁ u₂ : Fin s → ℝ) (v₁ v₂ : Fin r → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a : EReal) * form.dualFun u₁ v₁ + (b : EReal) * form.dualFun u₂ v₂ ≤
      form.dualFun (a • u₁ + b • u₂) (a • v₁ + b • v₂) := by
  refine (form.le_dualFun_iff).2 fun z ↦ ?_
  have h1 : (a : EReal) * form.dualFun u₁ v₁ ≤ (a : EReal) * (form.lagrangian z u₁ v₁ : EReal) :=
    ereal_mul_le_mul_of_nonneg ha (form.dualFun_le_lagrangian z u₁ v₁)
  have h2 : (b : EReal) * form.dualFun u₂ v₂ ≤ (b : EReal) * (form.lagrangian z u₂ v₂ : EReal) :=
    ereal_mul_le_mul_of_nonneg hb (form.dualFun_le_lagrangian z u₂ v₂)
  refine (add_le_add h1 h2).trans_eq ?_
  norm_cast
  exact (lagrangian_affine_combo z u₁ u₂ v₁ v₂ hab).symm

/-- Extended-real concavity of `θ_+`: for `0 ≤ a, 0 ≤ b, a + b = 1`,
`a * θ_+(u₁, v₁) + b * θ_+(u₂, v₂) ≤ θ_+(a • u₁ + b • u₂, a • v₁ + b • v₂)` in `EReal`. -/
theorem dualFunPlus_concave_ereal (u₁ u₂ : Fin s → ℝ) (v₁ v₂ : Fin r → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a : EReal) * form.dualFunPlus u₁ v₁ + (b : EReal) * form.dualFunPlus u₂ v₂ ≤
      form.dualFunPlus (a • u₁ + b • u₂) (a • v₁ + b • v₂) := by
  simpa only [dualFunPlus_apply, dualFun_apply, lagrangianPlus_apply, lagrangian_apply] using
    form.dualFun_concave_ereal u₁ u₂ v₁ v₂ ha hb hab

private lemma dualFun_ne_bot_combo {u₁ u₂ : Fin s → ℝ}
    {v₁ v₂ : Fin r → ℝ} (h1 : form.dualFun u₁ v₁ ≠ ⊥) (h2 : form.dualFun u₂ v₂ ≠ ⊥)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    form.dualFun (a • u₁ + b • u₂) (a • v₁ + b • v₂) ≠ ⊥ := by
  have hconc := form.dualFun_concave_ereal u₁ u₂ v₁ v₂ ha hb hab
  have hne : (a : EReal) * form.dualFun u₁ v₁ + (b : EReal) * form.dualFun u₂ v₂ ≠ ⊥ := by
    rw [ne_eq, EReal.add_eq_bot_iff, EReal.mul_eq_bot, EReal.mul_eq_bot]
    have ha_nn : (0 : EReal) ≤ a := EReal.coe_nonneg.2 ha
    have hb_nn : (0 : EReal) ≤ b := EReal.coe_nonneg.2 hb
    rintro (h | h)
    · rcases h with ⟨hbot, _⟩ | ⟨_, hbot⟩ | ⟨htop, _⟩ | ⟨hneg, _⟩
      · exact EReal.coe_ne_bot a hbot
      · exact h1 hbot
      · exact EReal.coe_ne_top a htop
      · exact not_lt.2 ha_nn hneg
    · rcases h with ⟨hbot, _⟩ | ⟨_, hbot⟩ | ⟨htop, _⟩ | ⟨hneg, _⟩
      · exact EReal.coe_ne_bot b hbot
      · exact h2 hbot
      · exact EReal.coe_ne_top b htop
      · exact not_lt.2 hb_nn hneg
  intro hbot
  rw [hbot, le_bot_iff] at hconc
  exact hne hconc

/-- On the effective dual domain `{p | (∀ i, 0 ≤ p.1 i) ∧ form.dualFun p.1 p.2 ≠ ⊥}`, the real
representative `p ↦ (form.dualFun p.1 p.2).toReal` is concave (`ConcaveOn ℝ`). -/
theorem concaveOn_toReal_dualFun [Nonempty E] [Nonempty F] :
    ConcaveOn ℝ {p : (Fin s → ℝ) × (Fin r → ℝ) | (∀ i, 0 ≤ p.1 i) ∧ form.dualFun p.1 p.2 ≠ ⊥}
      (fun p ↦ (form.dualFun p.1 p.2).toReal) := by
  refine ⟨fun p hp q hq a b ha hb hab ↦ ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i))
    (mul_nonneg hb (hq.1 i)), dualFun_ne_bot_combo hp.2 hq.2 ha hb hab⟩,
    fun p hp q hq a b ha hb hab ↦ ?_⟩
  have hbot := dualFun_ne_bot_combo hp.2 hq.2 ha hb hab
  have hp_top := form.dualFun_ne_top p.1 p.2
  have hq_top := form.dualFun_ne_top q.1 q.2
  have hcombo_top := form.dualFun_ne_top (a • p.1 + b • q.1) (a • p.2 + b • q.2)
  have hconc := form.dualFun_concave_ereal p.1 q.1 p.2 q.2 ha hb hab
  rw [← EReal.coe_toReal hp_top hp.2, ← EReal.coe_toReal hq_top hq.2,
    ← EReal.coe_toReal hcombo_top hbot] at hconc
  norm_cast at hconc

/-- On the effective non-negative dual domain `{p | (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j) ∧
form.dualFunPlus p.1 p.2 ≠ ⊥}`, the real representative `p ↦ (form.dualFunPlus p.1 p.2).toReal`
is concave (`ConcaveOn ℝ`). -/
theorem concaveOn_toReal_dualFunPlus [Nonempty E] [Nonempty F] :
    ConcaveOn ℝ
      {p : (Fin s → ℝ) × (Fin r → ℝ) |
        (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j) ∧ form.dualFunPlus p.1 p.2 ≠ ⊥}
      (fun p ↦ (form.dualFunPlus p.1 p.2).toReal) := by
  refine ⟨fun p hp q hq a b ha hb hab ↦
    ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)),
      fun j ↦ add_nonneg (mul_nonneg ha (hp.2.1 j)) (mul_nonneg hb (hq.2.1 j)), ?_⟩,
    fun p hp q hq a b ha hb hab ↦ ?_⟩
  · change form.dualFunPlus (a • p.1 + b • q.1) (a • p.2 + b • q.2) ≠ ⊥
    simpa only [dualFunPlus_apply, dualFun_apply, lagrangianPlus_apply, lagrangian_apply] using
      dualFun_ne_bot_combo (form := form) hp.2.2 hq.2.2 ha hb hab
  · have hconc := concaveOn_toReal_dualFun (form := form)
      |>.2 ⟨hp.1, hp.2.2⟩ ⟨hq.1, hq.2.2⟩ ha hb hab
    simpa only [dualFunPlus_apply, dualFun_apply, lagrangianPlus_apply, lagrangian_apply]
      using hconc

/-- Weak duality for `L`: for any `z`, `u`, and `v`, `θ(u, v) ≤ (L(z; u, v) : EReal)`. -/
theorem weakDuality_lagrangian (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ) :
    form.dualFun u v ≤ (form.lagrangian z u v : EReal) :=
  form.dualFun_le_lagrangian z u v

private lemma lagrangian_le_g_of_mem_feasibleSet {z : WithLp 2 (E × F)}
    (hz : z ∈ form.feasibleSet) {u : Fin s → ℝ} (hu : ∀ i, 0 ≤ u i) (v : Fin r → ℝ) :
    form.lagrangian z u v ≤ form.g z := by
  have hz' := (form.mem_feasibleSet_iff).1 hz
  rw [lagrangian_apply]
  have h1 : ∑ i, u i * form.gIneq i z ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hu i) (hz'.1 i)
  have h2 : ∑ j, v j * form.hEq j z = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hz'.2 j, mul_zero]
  linarith

/-- Weak duality for `(CNP)` and `(DCNP)`: for feasible `z` and `0 ≤ u`,
`θ(u, v) ≤ (g(z) : EReal)`. -/
theorem weakDuality_feasible {z : WithLp 2 (E × F)} (hz : z ∈ form.feasibleSet)
    (u : Fin s → ℝ) (v : Fin r → ℝ) (hu : ∀ i, 0 ≤ u i) :
    form.dualFun u v ≤ (form.g z : EReal) :=
  (form.dualFun_le_lagrangian z u v).trans
    (EReal.coe_le_coe (lagrangian_le_g_of_mem_feasibleSet hz hu v))

/-- Weak duality for `L_+`: for any `z`, `u`, and `v`,
`θ_+(u, v) ≤ (L_+(z; u, v) : EReal)`. -/
theorem weakDuality_lagrangianPlus (z : WithLp 2 (E × F)) (u : Fin s → ℝ) (v : Fin r → ℝ) :
    form.dualFunPlus u v ≤ (form.lagrangianPlus z u v : EReal) :=
  form.dualFunPlus_le_lagrangianPlus z u v

/-- Weak duality for `(CNP)` and `(PDCNP)`: for feasible `z` and `0 ≤ u`,
`θ_+(u, v) ≤ (g(z) : EReal)`. -/
theorem weakDuality_feasiblePlus {z : WithLp 2 (E × F)} (hz : z ∈ form.feasibleSet)
    (u : Fin s → ℝ) (v : Fin r → ℝ) (hu : ∀ i, 0 ≤ u i) :
    form.dualFunPlus u v ≤ (form.g z : EReal) :=
  (form.dualFunPlus_le_lagrangianPlus z u v).trans
    (EReal.coe_le_coe (by
      simpa only [lagrangianPlus_apply, lagrangian_apply] using
        lagrangian_le_g_of_mem_feasibleSet hz hu v))

/-- Optimality consequence for `(CNP)` and `(PDCNP)`: if `(g(z*) : EReal) = θ_+(u*, v*)` at a
feasible point `z*` with `0 ≤ u*`, then `z*` minimizes `g` on `feasibleSet` and `(u*, v*)`
maximizes `θ_+` on `{p | (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j)}`. -/
theorem strongDualityPlus_optimality {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ}
    {vStar : Fin r → ℝ} (hz : zStar ∈ form.feasibleSet) (hu : ∀ i, 0 ≤ uStar i)
    (heq : (form.g zStar : EReal) = form.dualFunPlus uStar vStar) :
    IsMinOn form.g form.feasibleSet zStar ∧
      IsMaxOn (fun p : (Fin s → ℝ) × (Fin r → ℝ) ↦ form.dualFunPlus p.1 p.2)
        {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2 j)} (uStar, vStar) := by
  refine ⟨fun z hz_mem ↦ ?_, fun p hp ↦ ?_⟩
  · exact EReal.coe_le_coe_iff.1 (heq ▸ form.weakDuality_feasiblePlus hz_mem uStar vStar hu)
  · change form.dualFunPlus p.1 p.2 ≤ form.dualFunPlus uStar vStar
    exact (form.weakDuality_feasiblePlus hz p.1 p.2 hp.1).trans_eq heq

end WeakDualityAndConcavity

/-! ### Hilbert-space calculus and strong duality -/

section StrongDuality

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {s r : ℕ}
  {form : ConvertibleForm E F s r}

omit [CompleteSpace E] [CompleteSpace F] in
private lemma differentiableAt_lagrangian {z : WithLp 2 (E × F)} {u : Fin s → ℝ} {v : Fin r → ℝ}
    (hg : DifferentiableAt ℝ form.g z) (hgI : ∀ i, DifferentiableAt ℝ (form.gIneq i) z)
    (hhE : ∀ j, DifferentiableAt ℝ (form.hEq j) z) :
    DifferentiableAt ℝ (fun w ↦ form.lagrangian w u v) z := by
  have hfn : (fun w ↦ form.lagrangian w u v) =
      fun w ↦ form.g w + (∑ i, u i * form.gIneq i w) + (∑ j, v j * form.hEq j w) := by
    ext w; exact form.lagrangian_apply w u v
  rw [hfn]
  refine (hg.add (DifferentiableAt.fun_sum fun i _ ↦ (hgI i).const_mul _)).add
    (DifferentiableAt.fun_sum fun j _ ↦ (hhE j).const_mul _)

/-- Gradient expansion of `z ↦ form.lagrangian z u v` at a point where `g`, `gIneq`, and `hEq`
are differentiable. -/
theorem gradient_lagrangian_eq {z : WithLp 2 (E × F)} (u : Fin s → ℝ) (v : Fin r → ℝ)
    (hg : DifferentiableAt ℝ form.g z) (hgI : ∀ i, DifferentiableAt ℝ (form.gIneq i) z)
    (hhE : ∀ j, DifferentiableAt ℝ (form.hEq j) z) :
    gradient (fun w ↦ form.lagrangian w u v) z =
      gradient form.g z + (∑ i, u i • gradient (form.gIneq i) z) +
        (∑ j, v j • gradient (form.hEq j) z) := by
  have h1 : HasGradientAt (fun w ↦ ∑ i, u i * form.gIneq i w)
      (∑ i, u i • gradient (form.gIneq i) z) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    have hsum : HasFDerivAt (fun w ↦ ∑ i, u i * form.gIneq i w)
        (∑ i ∈ Finset.univ, u i • fderiv ℝ (form.gIneq i) z) z :=
      HasFDerivAt.fun_sum fun i _ ↦ ((hgI i).hasFDerivAt.const_mul (u i))
    simp only [map_smul, toDual_gradient]
    exact hsum
  have h2 : HasGradientAt (fun w ↦ ∑ j, v j * form.hEq j w)
      (∑ j, v j • gradient (form.hEq j) z) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    have hsum : HasFDerivAt (fun w ↦ ∑ j, v j * form.hEq j w)
        (∑ j ∈ Finset.univ, v j • fderiv ℝ (form.hEq j) z) z :=
      HasFDerivAt.fun_sum fun j _ ↦ ((hhE j).hasFDerivAt.const_mul (v j))
    simp only [map_smul, toDual_gradient]
    exact hsum
  have htot : HasGradientAt (fun w ↦ form.lagrangian w u v)
      (gradient form.g z + (∑ i, u i • gradient (form.gIneq i) z) +
        (∑ j, v j • gradient (form.hEq j) z)) z := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, toDual_gradient]
    have hf := (hg.hasFDerivAt.add h1.hasFDerivAt).add h2.hasFDerivAt
    convert hf using 1
    ext w; exact (form.lagrangian_apply w u v).symm
  exact htot.gradient

/-- Gradient expansion of `z ↦ form.lagrangianPlus z u v` at a point where `g`, `gIneq`, and
`hEq` are differentiable. -/
theorem gradient_lagrangianPlus_eq {z : WithLp 2 (E × F)} (u : Fin s → ℝ) (v : Fin r → ℝ)
    (hg : DifferentiableAt ℝ form.g z) (hgI : ∀ i, DifferentiableAt ℝ (form.gIneq i) z)
    (hhE : ∀ j, DifferentiableAt ℝ (form.hEq j) z) :
    gradient (fun w ↦ form.lagrangianPlus w u v) z =
      gradient form.g z + (∑ i, u i • gradient (form.gIneq i) z) +
        (∑ j, v j • gradient (form.hEq j) z) := by
  simpa only [lagrangianPlus_apply, lagrangian_apply] using
    gradient_lagrangian_eq u v hg hgI hhE

private lemma convexOn_finset_sum {H ι : Type*} [AddCommGroup H] [Module ℝ H] {t : Finset ι}
    {φ : ι → H → ℝ} (hφ : ∀ i ∈ t, ConvexOn ℝ Set.univ (φ i)) :
    ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ t, φ i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have h1 : ConvexOn ℝ Set.univ (φ a) := hφ a (Finset.mem_insert_self a s)
    have h2 : ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ s, φ i z) :=
      ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun z _ ↦ (Finset.sum_insert ha (f := fun i ↦ φ i z)).symm

omit [CompleteSpace E] [CompleteSpace F] in
private lemma convexOn_lagrangian_of_nonneg (hconv : form.IsConvex) {u : Fin s → ℝ}
    {v : Fin r → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    ConvexOn ℝ Set.univ (fun z ↦ form.lagrangian z u v) := by
  have hc := (form.isConvex_iff).1 hconv
  have h1 : ConvexOn ℝ Set.univ (fun z ↦ ∑ i, u i * form.gIneq i z) :=
    convexOn_finset_sum fun i _ ↦ (hc.2.1 i).smul (hu i)
  have h2 : ConvexOn ℝ Set.univ (fun z ↦ ∑ j, v j * form.hEq j z) :=
    convexOn_finset_sum fun j _ ↦ (hc.2.2 j).smul (hv j)
  exact ((hc.1.add h1).add h2).congr fun z _ ↦ (form.lagrangian_apply z u v).symm

private lemma convexOn_gradient_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ) {zStar : H}
    (hdiff : DifferentiableAt ℝ φ zStar) (z : H) :
    ⟪gradient φ zStar, z - zStar⟫ ≤ φ z - φ zStar := by
  let ψ : ℝ → ℝ := fun t ↦ φ (AffineMap.lineMap zStar z t)
  have hψ : ConvexOn ℝ Set.univ ψ := hconv.comp_affineMap (AffineMap.lineMap zStar z)
  have hderiv : HasDerivAt ψ ⟪gradient φ zStar, z - zStar⟫ 0 := by
    have hd0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ H (gradient φ zStar))
        (AffineMap.lineMap zStar z (0 : ℝ)) := by
      rw [AffineMap.lineMap_apply_zero]
      exact hdiff.hasGradientAt.hasFDerivAt
    have hd := hd0.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
    rw [InnerProductSpace.toDual_apply_apply] at hd
    exact hd
  have hslope := hψ.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hderiv
  simpa [ψ, slope_def_field] using hslope

private lemma convexOn_gradient_eq_zero_isMinOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} (hconv : ConvexOn ℝ Set.univ φ)
    {zStar : H} (hdiff : DifferentiableAt ℝ φ zStar) (hgrad : gradient φ zStar = 0) :
    IsMinOn φ Set.univ zStar := fun z _ ↦ by
  have hle := convexOn_gradient_sub_le hconv hdiff z
  rw [hgrad, inner_zero_left] at hle
  change φ zStar ≤ φ z
  linarith

private lemma isMinOn_univ_gradient_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {zStar : H}
    (hmin : IsMinOn φ Set.univ zStar) : gradient φ zStar = 0 := by
  have hloc : IsLocalMin φ zStar := hmin.isLocalMin Filter.univ_mem
  rw [gradient, hloc.fderiv_eq_zero, map_zero]

/-- Necessary first-order condition for strong duality of `L`: if `L(z*; u*, v*) = θ(u*, v*)`
for a differentiable form, then `∇ L(z*; u*, v*) = 0`. -/
theorem strongDuality_lagrangian_gradient {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ}
    {vStar : Fin r → ℝ} (hdiff : form.IsDifferentiable)
    (heq : (form.lagrangian zStar uStar vStar : EReal) = form.dualFun uStar vStar) :
    gradient (fun z ↦ form.lagrangian z uStar vStar) zStar = 0 ∧
      gradient form.g zStar + (∑ i, uStar i • gradient (form.gIneq i) zStar) +
        (∑ j, vStar j • gradient (form.hEq j) zStar) = 0 := by
  have hmin : IsMinOn (fun z ↦ form.lagrangian z uStar vStar) Set.univ zStar :=
    form.isMinOn_univ_iff_lagrangian_eq_dualFun.2 heq
  have hgrad : gradient (fun z ↦ form.lagrangian z uStar vStar) zStar = 0 :=
    isMinOn_univ_gradient_eq_zero hmin
  have hd := (form.isDifferentiable_iff).1 hdiff
  have hexp := gradient_lagrangian_eq uStar vStar (hd.2.2.1 zStar)
    (fun i ↦ hd.2.2.2.1 i zStar) (fun j ↦ hd.2.2.2.2 j zStar)
  exact ⟨hgrad, hexp.symm.trans hgrad⟩

/-- Strong duality for `(CNP)` and `(DCNP)`: if `(g(z*) : EReal) = θ(u*, v*)` at a feasible
point `z*` with `0 ≤ u*` for a differentiable form, then gradient stationarity and complementary
slackness hold, `z*` minimizes `g` on `feasibleSet`, and `(u*, v*)` maximizes `θ` on
`{p | ∀ i, 0 ≤ p.1 i}`. -/
theorem strongDuality_of_g_eq_dualFun {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ}
    {vStar : Fin r → ℝ} (hz : zStar ∈ form.feasibleSet) (hu : ∀ i, 0 ≤ uStar i)
    (hdiff : form.IsDifferentiable) (heq : (form.g zStar : EReal) = form.dualFun uStar vStar) :
    (gradient form.g zStar + (∑ i, uStar i • gradient (form.gIneq i) zStar) +
        (∑ j, vStar j • gradient (form.hEq j) zStar) = 0) ∧
      (∀ i, uStar i * form.gIneq i zStar = 0) ∧
      IsMinOn form.g form.feasibleSet zStar ∧
      IsMaxOn (fun p : (Fin s → ℝ) × (Fin r → ℝ) ↦ form.dualFun p.1 p.2)
        {p | ∀ i, 0 ≤ p.1 i} (uStar, vStar) := by
  have hz' := (form.mem_feasibleSet_iff).1 hz
  have hle_L : form.lagrangian zStar uStar vStar ≤ form.g zStar :=
    lagrangian_le_g_of_mem_feasibleSet hz hu vStar
  have hge_L : form.g zStar ≤ form.lagrangian zStar uStar vStar :=
    EReal.coe_le_coe_iff.1 (heq ▸ form.dualFun_le_lagrangian zStar uStar vStar)
  have hL_eq_g : form.lagrangian zStar uStar vStar = form.g zStar := le_antisymm hle_L hge_L
  have hL_eq_dual : (form.lagrangian zStar uStar vStar : EReal) = form.dualFun uStar vStar := by
    rw [hL_eq_g, heq]
  have hgrad := (strongDuality_lagrangian_gradient hdiff hL_eq_dual).2
  have hsum_h : ∑ j, vStar j * form.hEq j zStar = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hz'.2 j, mul_zero]
  have hsum_g : ∑ i, uStar i * form.gIneq i zStar = 0 := by
    rw [lagrangian_apply, hsum_h, add_zero] at hL_eq_g
    linarith
  have hcomp : ∀ i, uStar i * form.gIneq i zStar = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hu k) (hz'.1 k)).1 hsum_g i (Finset.mem_univ i)
  have hcnp : IsMinOn form.g form.feasibleSet zStar := fun z hz_mem ↦
    EReal.coe_le_coe_iff.1 (heq ▸ form.weakDuality_feasible hz_mem uStar vStar hu)
  have hdcnp : IsMaxOn (fun p : (Fin s → ℝ) × (Fin r → ℝ) ↦ form.dualFun p.1 p.2)
      {p | ∀ i, 0 ≤ p.1 i} (uStar, vStar) := fun p hp ↦ by
    change form.dualFun p.1 p.2 ≤ form.dualFun uStar vStar
    exact (form.weakDuality_feasible hz p.1 p.2 hp).trans_eq heq
  exact ⟨hgrad, hcomp, hcnp, hdcnp⟩

/-- Under `form.Represents f`, zero duality gap at `zStar ∈ form.exactSet f` implies that
`fstLp zStar` is a global minimizer of `f` on `Set.univ`. -/
theorem strongDuality_isMinOn_uop {f : E → ℝ} (hrep : form.Represents f)
    {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ} {vStar : Fin r → ℝ}
    (hmem : zStar ∈ form.exactSet f) (hu : ∀ i, 0 ≤ uStar i) (hdiff : form.IsDifferentiable)
    (heq : (form.g zStar : EReal) = form.dualFun uStar vStar) :
    IsMinOn f Set.univ (fstLp zStar) :=
  (form.isMinOn_feasibleSet_mem_exactSet hrep hmem.1
    (strongDuality_of_g_eq_dualFun hmem.1 hu hdiff heq).2.2.1).2

/-- Necessary and sufficient gradient condition for `L_+(z*; u*, v*) = θ_+(u*, v*)` when
`0 ≤ u*`, `0 ≤ v*`, and `form.IsDifferentiable`. -/
theorem strongDualityPlus_gradient_iff {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ}
    {vStar : Fin r → ℝ} (hu : ∀ i, 0 ≤ uStar i) (hv : ∀ j, 0 ≤ vStar j)
    (hdiff : form.IsDifferentiable) :
    gradient form.g zStar + (∑ i, uStar i • gradient (form.gIneq i) zStar) +
        (∑ j, vStar j • gradient (form.hEq j) zStar) = 0 ↔
      (form.lagrangianPlus zStar uStar vStar : EReal) = form.dualFunPlus uStar vStar := by
  have hd := (form.isDifferentiable_iff).1 hdiff
  have hexp := gradient_lagrangianPlus_eq (form := form) uStar vStar (hd.2.2.1 zStar)
    (fun i ↦ hd.2.2.2.1 i zStar) (fun j ↦ hd.2.2.2.2 j zStar)
  refine ⟨fun hgrad ↦ ?_, fun heq ↦ ?_⟩
  · have hconvL : ConvexOn ℝ Set.univ (fun z ↦ form.lagrangianPlus z uStar vStar) := by
      simpa only [lagrangianPlus_apply, lagrangian_apply] using
        convexOn_lagrangian_of_nonneg (form := form) hd.1 hu hv
    have hdiffL : DifferentiableAt ℝ (fun z ↦ form.lagrangianPlus z uStar vStar) zStar := by
      simpa only [lagrangianPlus_apply, lagrangian_apply] using
        differentiableAt_lagrangian (form := form) (hd.2.2.1 zStar)
          (fun i ↦ hd.2.2.2.1 i zStar) (fun j ↦ hd.2.2.2.2 j zStar)
    have hmin := convexOn_gradient_eq_zero_isMinOn hconvL hdiffL (hexp.trans hgrad)
    exact form.isMinOn_univ_iff_lagrangianPlus_eq_dualFunPlus.1 hmin
  · have hmin := form.isMinOn_univ_iff_lagrangianPlus_eq_dualFunPlus.2 heq
    exact hexp.symm.trans (isMinOn_univ_gradient_eq_zero hmin)

/-- Necessary and sufficient KKT condition for `(g(z*) : EReal) = θ_+(u*, v*)` at a feasible
point `z*` with `0 ≤ u*`, `0 ≤ v*`, and `form.IsDifferentiable`. -/
theorem strongDualityPlus_kkt_iff {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ}
    {vStar : Fin r → ℝ} (hz : zStar ∈ form.feasibleSet) (hu : ∀ i, 0 ≤ uStar i)
    (hv : ∀ j, 0 ≤ vStar j) (hdiff : form.IsDifferentiable) :
    (gradient form.g zStar + (∑ i, uStar i • gradient (form.gIneq i) zStar) +
          (∑ j, vStar j • gradient (form.hEq j) zStar) = 0 ∧
        (∀ i, uStar i * form.gIneq i zStar = 0)) ↔
      (form.g zStar : EReal) = form.dualFunPlus uStar vStar := by
  have hz' := (form.mem_feasibleSet_iff).1 hz
  have hsum_h : ∑ j, vStar j * form.hEq j zStar = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hz'.2 j, mul_zero]
  refine ⟨fun ⟨hgrad, hcomp⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hL_eq_g : form.lagrangianPlus zStar uStar vStar = form.g zStar := by
      rw [lagrangianPlus_apply, hsum_h, Finset.sum_eq_zero fun i _ ↦ hcomp i, add_zero, add_zero]
    rw [← hL_eq_g]
    exact (strongDualityPlus_gradient_iff hu hv hdiff).1 hgrad
  · have hagr := form.lagrangian_and_dualFun_eq_plus uStar vStar
    have heq' : (form.g zStar : EReal) = form.dualFun uStar vStar := by
      rw [heq, hagr.2]
    have hsd := strongDuality_of_g_eq_dualFun hz hu hdiff heq'
    exact ⟨hsd.1, hsd.2.1⟩

end StrongDuality

/-! ### Saddle-point characterizations and errata repairs -/

section Corollary4AndProposition5

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {s r : ℕ}
  {form : ConvertibleForm E F s r}

/-- Repaired zero-gap criterion for `L`: if `L(·; u*, v*)` is globally convex, differentiable at
`z*`, and has vanishing gradient at `z*`, then `(L(z*; u*, v*) : EReal) = θ(u*, v*)`. -/
theorem corollary4_i {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ} {vStar : Fin r → ℝ}
    (hconv : ConvexOn ℝ Set.univ (fun z ↦ form.lagrangian z uStar vStar))
    (hdiff : DifferentiableAt ℝ (fun z ↦ form.lagrangian z uStar vStar) zStar)
    (hgrad : gradient (fun z ↦ form.lagrangian z uStar vStar) zStar = 0) :
    (form.lagrangian zStar uStar vStar : EReal) = form.dualFun uStar vStar :=
  form.isMinOn_univ_iff_lagrangian_eq_dualFun.1
    (convexOn_gradient_eq_zero_isMinOn hconv hdiff hgrad)

/-- Repaired zero-gap criterion for `(CNP)` with `L`: under feasibility `z* ∈ feasibleSet`,
global convexity of `L(·; u*, v*)`, differentiability and gradient stationarity at `z*`, and
complementary slackness `u*ᵢ gᵢ(z*) = 0`, we have `(g(z*) : EReal) = θ(u*, v*)`. -/
theorem corollary4_ii {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ} {vStar : Fin r → ℝ}
    (hz : zStar ∈ form.feasibleSet)
    (hconv : ConvexOn ℝ Set.univ (fun z ↦ form.lagrangian z uStar vStar))
    (hdiff : DifferentiableAt ℝ (fun z ↦ form.lagrangian z uStar vStar) zStar)
    (hgrad : gradient (fun z ↦ form.lagrangian z uStar vStar) zStar = 0)
    (hcomp : ∀ i, uStar i * form.gIneq i zStar = 0) :
    (form.g zStar : EReal) = form.dualFun uStar vStar := by
  have hz' := (form.mem_feasibleSet_iff).1 hz
  have hsum_h : ∑ j, vStar j * form.hEq j zStar = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hz'.2 j, mul_zero]
  have hL_eq_g : form.lagrangian zStar uStar vStar = form.g zStar := by
    rw [lagrangian_apply, hsum_h, Finset.sum_eq_zero fun i _ ↦ hcomp i, add_zero, add_zero]
  rw [← hL_eq_g]
  exact corollary4_i hconv hdiff hgrad

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- Forward implication of the saddle-point characterization for `L`: every saddle point
`(z*; u*, v*)` of `L` satisfies `(L(z*; u*, v*) : EReal) = θ(u*, v*)`. -/
theorem isSaddlePoint_mp {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ} {vStar : Fin r → ℝ}
    (hs : form.IsSaddlePoint zStar uStar vStar) :
    (form.lagrangian zStar uStar vStar : EReal) = form.dualFun uStar vStar :=
  form.isMinOn_univ_iff_lagrangian_eq_dualFun.1 fun z _ ↦
    ((form.isSaddlePoint_iff).1 hs).2.2 z

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- Forward implication of the saddle-point characterization for `L_+`: every saddle point
`(z*; u*, v*)` of `L_+` satisfies `(L_+(z*; u*, v*) : EReal) = θ_+(u*, v*)`. -/
theorem isSaddlePointPlus_mp {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ} {vStar : Fin r → ℝ}
    (hs : form.IsSaddlePointPlus zStar uStar vStar) :
    (form.lagrangianPlus zStar uStar vStar : EReal) = form.dualFunPlus uStar vStar :=
  form.isMinOn_univ_iff_lagrangianPlus_eq_dualFunPlus.1 fun z _ ↦
    ((form.isSaddlePointPlus_iff).1 hs).2.2.2 z

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- Repaired saddle-point characterization for `L` in terms of `L(z*; u*, v*) = θ(u*, v*)`:
assuming `z* ∈ feasibleSet`, complementary slackness `u*ᵢ gᵢ(z*) = 0`, and `0 ≤ u*`,
`(z*; u*, v*)` is a saddle point of `L` iff `(L(z*; u*, v*) : EReal) = θ(u*, v*)`. -/
theorem isSaddlePoint_iff_lagrangian_eq_dualFun {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ}
    {vStar : Fin r → ℝ} (hz : zStar ∈ form.feasibleSet)
    (hcomp : ∀ i, uStar i * form.gIneq i zStar = 0) (hu : ∀ i, 0 ≤ uStar i) :
    form.IsSaddlePoint zStar uStar vStar ↔
      (form.lagrangian zStar uStar vStar : EReal) = form.dualFun uStar vStar := by
  refine ⟨isSaddlePoint_mp, fun heq ↦ (form.isSaddlePoint_iff).2 ⟨hu, fun u hu' v ↦ ?_, fun z ↦ ?_⟩⟩
  · have hz' := (form.mem_feasibleSet_iff).1 hz
    have hL_u : form.lagrangian zStar u v ≤ form.g zStar :=
      lagrangian_le_g_of_mem_feasibleSet hz hu' v
    have hL_uStar : form.lagrangian zStar uStar vStar = form.g zStar := by
      rw [lagrangian_apply, Finset.sum_eq_zero fun i _ ↦ hcomp i,
        Finset.sum_eq_zero fun j _ ↦ by rw [hz'.2 j, mul_zero], add_zero, add_zero]
    exact hL_u.trans_eq hL_uStar.symm
  · exact (form.isMinOn_univ_iff_lagrangian_eq_dualFun.2 heq) (mem_univ z)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- Repaired saddle-point characterization for `L_+` in terms of `L_+(z*; u*, v*) = θ_+(u*, v*)`:
assuming `z* ∈ feasibleSet`, complementary slackness `u*ᵢ gᵢ(z*) = 0`, `0 ≤ u*`, and `0 ≤ v*`,
`(z*; u*, v*)` is a saddle point of `L_+` iff `(L_+(z*; u*, v*) : EReal) = θ_+(u*, v*)`. -/
theorem isSaddlePointPlus_iff_lagrangianPlus_eq_dualFunPlus {zStar : WithLp 2 (E × F)}
    {uStar : Fin s → ℝ} {vStar : Fin r → ℝ} (hz : zStar ∈ form.feasibleSet)
    (hcomp : ∀ i, uStar i * form.gIneq i zStar = 0) (hu : ∀ i, 0 ≤ uStar i)
    (hv : ∀ j, 0 ≤ vStar j) :
    form.IsSaddlePointPlus zStar uStar vStar ↔
      (form.lagrangianPlus zStar uStar vStar : EReal) = form.dualFunPlus uStar vStar := by
  refine ⟨isSaddlePointPlus_mp, fun heq ↦ (form.isSaddlePointPlus_iff).2
    ⟨hu, hv, fun u hu' v _ ↦ ?_, fun z ↦ ?_⟩⟩
  · have hiff := (form.isSaddlePoint_iff_lagrangian_eq_dualFun hz hcomp hu).2 (by
      simpa only [lagrangianPlus_apply, lagrangian_apply, dualFunPlus_apply, dualFun_apply]
        using heq)
    simpa only [lagrangianPlus_apply, lagrangian_apply] using
      ((form.isSaddlePoint_iff).1 hiff).2.1 u hu' v
  · exact (form.isMinOn_univ_iff_lagrangianPlus_eq_dualFunPlus.2 heq) (mem_univ z)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- Saddle-point characterization for `L` in terms of `g`: under `z* ∈ feasibleSet`,
`u*ᵢ gᵢ(z*) = 0`, and `0 ≤ u*`, `(z*; u*, v*)` is a saddle point of `L` iff
`(g(z*) : EReal) = θ(u*, v*)`. -/
theorem isSaddlePoint_iff_g_eq_dualFun {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ}
    {vStar : Fin r → ℝ} (hz : zStar ∈ form.feasibleSet)
    (hcomp : ∀ i, uStar i * form.gIneq i zStar = 0) (hu : ∀ i, 0 ≤ uStar i) :
    form.IsSaddlePoint zStar uStar vStar ↔ (form.g zStar : EReal) = form.dualFun uStar vStar := by
  have hz' := (form.mem_feasibleSet_iff).1 hz
  have hL_eq_g : form.lagrangian zStar uStar vStar = form.g zStar := by
    rw [lagrangian_apply, Finset.sum_eq_zero fun i _ ↦ hcomp i,
      Finset.sum_eq_zero fun j _ ↦ by rw [hz'.2 j, mul_zero], add_zero, add_zero]
  rw [← hL_eq_g]
  exact form.isSaddlePoint_iff_lagrangian_eq_dualFun hz hcomp hu

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- Saddle-point characterization for `L_+` in terms of `g`: under `z* ∈ feasibleSet`,
`u*ᵢ gᵢ(z*) = 0`, `0 ≤ u*`, and `0 ≤ v*`, `(z*; u*, v*)` is a saddle point of `L_+` iff
`(g(z*) : EReal) = θ_+(u*, v*)`. -/
theorem isSaddlePointPlus_iff_g_eq_dualFunPlus {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ}
    {vStar : Fin r → ℝ} (hz : zStar ∈ form.feasibleSet)
    (hcomp : ∀ i, uStar i * form.gIneq i zStar = 0) (hu : ∀ i, 0 ≤ uStar i)
    (hv : ∀ j, 0 ≤ vStar j) :
    form.IsSaddlePointPlus zStar uStar vStar ↔
      (form.g zStar : EReal) = form.dualFunPlus uStar vStar := by
  have hz' := (form.mem_feasibleSet_iff).1 hz
  have hL_eq_g : form.lagrangianPlus zStar uStar vStar = form.g zStar := by
    rw [lagrangianPlus_apply, Finset.sum_eq_zero fun i _ ↦ hcomp i,
      Finset.sum_eq_zero fun j _ ↦ by rw [hz'.2 j, mul_zero], add_zero, add_zero]
  rw [← hL_eq_g]
  exact form.isSaddlePointPlus_iff_lagrangianPlus_eq_dualFunPlus hz hcomp hu hv

end Corollary4AndProposition5

/-! ### Exact augmented Lagrangian penalties -/

section Theorem8

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {s r : ℕ}
  {form : ConvertibleForm E F s r}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] in
/-- Exact penalty theorem for `A`: if `z* ∈ feasibleSet` and
`(L(z*; u*, v*) : EReal) = θ(u*, v*)`, then `z*` minimizes `A(·; u*, v*, ρ)` globally for every
`ρ > 0`. -/
theorem isMinOn_augLagrangian_of_eq_dualFun {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ}
    {vStar : Fin r → ℝ} (hz : zStar ∈ form.feasibleSet)
    (heq : (form.lagrangian zStar uStar vStar : EReal) = form.dualFun uStar vStar) :
    ∀ ρ > 0, IsMinOn (fun z ↦ form.augLagrangian z uStar vStar ρ) Set.univ zStar := by
  intro ρ hρ z _
  have hL : form.lagrangian zStar uStar vStar ≤ form.lagrangian z uStar vStar :=
    (form.isMinOn_univ_iff_lagrangian_eq_dualFun.2 heq) (mem_univ z)
  have hA_le := form.lagrangian_le_augLagrangian z uStar vStar hρ.le
  dsimp only
  rw [form.augLagrangian_of_mem_feasibleSet hz uStar vStar ρ]
  exact hL.trans hA_le

private lemma hasFDerivAt_max_zero_sq_of_nonpos {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : H → ℝ} {zStar : H} (hφ : φ zStar ≤ 0) (hdiff : DifferentiableAt ℝ φ zStar) :
    HasFDerivAt (fun z ↦ (max (φ z) 0) ^ 2) (0 : H →L[ℝ] ℝ) zStar := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h0 : max (φ zStar) 0 = 0 := max_eq_right hφ
  simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_apply]
  have hO : ∃ C > 0, ∃ r > 0, ∀ h : H, ‖h‖ < r → ‖φ (zStar + h) - φ zStar‖ ≤ C * ‖h‖ := by
    obtain ⟨C, hC⟩ := hdiff.hasFDerivAt.isBigO_sub.bound
    have hC' : ∃ r > 0, ∀ h : H, ‖h‖ < r → ‖φ (zStar + h) - φ zStar‖ ≤ max C 1 * ‖h‖ := by
      rw [Filter.Eventually, Metric.mem_nhds_iff] at hC
      obtain ⟨r, hr, hball⟩ := hC
      refine ⟨r, hr, fun h hh ↦ ?_⟩
      have hmem : zStar + h ∈ Metric.ball zStar r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hh
      have hb : ‖φ (zStar + h) - φ zStar‖ ≤ C * ‖zStar + h - zStar‖ := hball hmem
      rw [add_sub_cancel_left] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg h))
    obtain ⟨r, hr, hbound⟩ := hC'
    exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), r, hr, hbound⟩
  obtain ⟨C, hC_pos, r, hr_pos, hbound⟩ := hO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hmin_pos : 0 < min r (c / C ^ 2) := lt_min hr_pos (div_pos hc (sq_pos_of_pos hC_pos))
  filter_upwards [Metric.ball_mem_nhds (0 : H) hmin_pos] with h hh
  rw [mem_ball_zero_iff] at hh
  have hh_r : ‖h‖ < r := hh.trans_le (min_le_left _ _)
  have hh_c : ‖h‖ < c / C ^ 2 := hh.trans_le (min_le_right _ _)
  have hmax_le : max (φ (zStar + h)) 0 ≤ ‖φ (zStar + h) - φ zStar‖ := by
    refine max_le ?_ (norm_nonneg _)
    have h1 : φ (zStar + h) ≤ φ (zStar + h) - φ zStar := by linarith
    exact h1.trans (Real.le_norm_self _)
  have hsq : (max (φ (zStar + h)) 0) ^ 2 ≤ (C * ‖h‖) ^ 2 :=
    sq_le_sq' (by linarith [le_max_right (φ (zStar + h)) 0, mul_nonneg hC_pos.le (norm_nonneg h)])
      (hmax_le.trans (hbound h hh_r))
  have hC2 : C ^ 2 * ‖h‖ ≤ c := by
    have := mul_le_mul_of_nonneg_left hh_c.le (sq_nonneg C)
    rwa [mul_div_cancel₀ _ (sq_pos_of_pos hC_pos).ne'] at this
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    (max (φ (zStar + h)) 0) ^ 2 ≤ C ^ 2 * ‖h‖ * ‖h‖ := by linarith [hsq]
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hC2 (norm_nonneg h)

omit [CompleteSpace E] [CompleteSpace F] in
private lemma hasFDerivAt_augLagrangianPlus_of_mem_feasibleSet {zStar : WithLp 2 (E × F)}
    (hz : zStar ∈ form.feasibleSet) (uStar : Fin s → ℝ) (vStar : Fin r → ℝ) (ρ : ℝ)
    (hg : DifferentiableAt ℝ form.g zStar) (hgI : ∀ i, DifferentiableAt ℝ (form.gIneq i) zStar)
    (hhE : ∀ j, DifferentiableAt ℝ (form.hEq j) zStar) :
    HasFDerivAt (fun z ↦ form.augLagrangianPlus z uStar vStar ρ)
      (fderiv ℝ (fun z ↦ form.lagrangianPlus z uStar vStar) zStar) zStar := by
  have hz' := (form.mem_feasibleSet_iff).1 hz
  have hdiffL : DifferentiableAt ℝ (fun z ↦ form.lagrangianPlus z uStar vStar) zStar := by
    simpa only [lagrangianPlus_apply, lagrangian_apply] using
      differentiableAt_lagrangian (form := form) hg hgI hhE
  have hp1 : HasFDerivAt (fun z ↦ ρ * ∑ i, (max (form.gIneq i z) 0) ^ 2)
      (0 : WithLp 2 (E × F) →L[ℝ] ℝ) zStar := by
    have hsum : HasFDerivAt (fun z ↦ ∑ i, (max (form.gIneq i z) 0) ^ 2)
        (0 : WithLp 2 (E × F) →L[ℝ] ℝ) zStar := by
      simpa using HasFDerivAt.fun_sum fun i _ ↦
        hasFDerivAt_max_zero_sq_of_nonpos (hz'.1 i) (hgI i)
    simpa using hsum.const_mul ρ
  have hp2 : HasFDerivAt (fun z ↦ ρ * ∑ j, (form.hEq j z) ^ 2)
      (0 : WithLp 2 (E × F) →L[ℝ] ℝ) zStar := by
    have hsum : HasFDerivAt (fun z ↦ ∑ j, (form.hEq j z) ^ 2)
        (0 : WithLp 2 (E × F) →L[ℝ] ℝ) zStar := by
      have hterm : ∀ j, HasFDerivAt (fun z ↦ (form.hEq j z) ^ 2)
          (0 : WithLp 2 (E × F) →L[ℝ] ℝ) zStar := fun j ↦ by
        have hsq := (hhE j).hasFDerivAt.pow 2
        simpa [hz'.2 j] using hsq
      simpa using HasFDerivAt.fun_sum fun j _ ↦ hterm j
    simpa using hsum.const_mul ρ
  have hadd := (hdiffL.hasFDerivAt.add hp1).add hp2
  convert hadd using 1
  · ext z
    simp only [form.augLagrangianPlus_apply, Pi.add_apply]
  · simp

/-- Exact augmented Lagrangian penalty theorem for `A_+`: under `z* ∈ feasibleSet`, `0 ≤ u*`,
`0 ≤ v*`, and `form.IsDifferentiable`, gradient stationarity of `L_+` at `(z*; u*, v*)` holds iff
`z*` minimizes `A_+(·; u*, v*, ρ)` globally for every `ρ > 0`. -/
theorem gradient_lagrangianPlus_eq_zero_iff_isMinOn_augLagrangianPlus
    {zStar : WithLp 2 (E × F)} {uStar : Fin s → ℝ} {vStar : Fin r → ℝ}
    (hz : zStar ∈ form.feasibleSet) (hu : ∀ i, 0 ≤ uStar i) (hv : ∀ j, 0 ≤ vStar j)
    (hdiff : form.IsDifferentiable) :
    gradient form.g zStar + (∑ i, uStar i • gradient (form.gIneq i) zStar) +
        (∑ j, vStar j • gradient (form.hEq j) zStar) = 0 ↔
      ∀ ρ > 0, IsMinOn (fun z ↦ form.augLagrangianPlus z uStar vStar ρ) Set.univ zStar := by
  have hd := (form.isDifferentiable_iff).1 hdiff
  refine ⟨fun hgrad ρ hρ z _ ↦ ?_, fun hmin ↦ ?_⟩
  · have heq := (strongDualityPlus_gradient_iff hu hv hdiff).1 hgrad
    have hL : form.lagrangianPlus zStar uStar vStar ≤ form.lagrangianPlus z uStar vStar :=
      (form.isMinOn_univ_iff_lagrangianPlus_eq_dualFunPlus.2 heq) (mem_univ z)
    have hA_le := form.lagrangianPlus_le_augLagrangianPlus z uStar vStar hρ.le
    dsimp only
    rw [form.augLagrangianPlus_of_mem_feasibleSet hz uStar vStar ρ]
    exact hL.trans hA_le
  · have hmin1 : IsMinOn (fun z ↦ form.augLagrangianPlus z uStar vStar 1) Set.univ zStar :=
      hmin 1 one_pos
    have hloc1 : IsLocalMin (fun z ↦ form.augLagrangianPlus z uStar vStar 1) zStar :=
      hmin1.isLocalMin Filter.univ_mem
    have hf0 : fderiv ℝ (fun z ↦ form.augLagrangianPlus z uStar vStar 1) zStar = 0 :=
      hloc1.fderiv_eq_zero
    have hfd := hasFDerivAt_augLagrangianPlus_of_mem_feasibleSet hz uStar vStar 1
      (hd.2.2.1 zStar) (fun i ↦ hd.2.2.2.1 i zStar) (fun j ↦ hd.2.2.2.2 j zStar)
    have hfL : fderiv ℝ (fun z ↦ form.lagrangianPlus z uStar vStar) zStar = 0 :=
      hfd.fderiv.symm.trans hf0
    have hgradL : gradient (fun z ↦ form.lagrangianPlus z uStar vStar) zStar = 0 := by
      rw [gradient, hfL, map_zero]
    have hexp := gradient_lagrangianPlus_eq (form := form) uStar vStar (hd.2.2.1 zStar)
      (fun i ↦ hd.2.2.2.1 i zStar) (fun j ↦ hd.2.2.2.2 j zStar)
    exact hexp.symm.trans hgradL

end Theorem8

end ConvertibleForm

end Papers.arxiv_2201_04264
