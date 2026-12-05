module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Eco-Evolutionary
   Dynamics of Bimatrix Games", arXiv:2208.13306, https://arxiv.org/abs/2208.13306v2, DOI:
   https://doi.org/10.1098/rspa.2022.0567. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2208_13306.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Coexistence Saddle Linearization, Closed-Form Flows, and Eigenmanifolds

Planar Jacobian linearization of the bimatrix replicator system at its interior coexistence
equilibrium, closed-form hyperbolic saddle solutions with eigenbasis completeness and uniqueness,
autonomous saddle flow, stable and unstable eigenmanifolds with vertical reflection symmetry, and
contracting and expanding saddle coordinates, proved under standard Lean axioms.

## Main declarations

* **Linearization**: `saddleAlpha`, `saddleBeta`, `saddleJacobian`, `linearSaddleVec`,
  `bimatrixReplicatorVec_coexist_eq_zero`, `hasFDerivAt_bimatrixReplicatorVec_coexist`.
* **Flows, eigenmanifolds, saddle coordinates**: `linearSaddleSol`, `hasDerivAt_linearSaddleSol`,
  `existsUnique_eq_linearSaddleSol`, `linearSaddleFlow`, `eigSlope`, `unstableManifold`,
  `stableManifold`, `reflectVertical`, `image_reflectVertical_manifolds`, `saddleS`, `saddleU`,
  `saddleS_linearSaddleFlow`, `saddleU_linearSaddleFlow`, `saddleS_mul_saddleU_linearSaddleFlow`,
  `tendsto_norm_linearSaddleFlow_atTop_of_mem_unstableManifold`,
  `tendsto_linearSaddleFlow_atTop_of_mem_stableManifold`.

## Source correspondence

* `main.tex` (`arXiv:2208.13306` / `arXiv:2208.13306v2`):
  Section 6 (`main.tex:646-716`): coexistence linearization (`main.tex:650-690`), closed-form
  saddle solutions, stable/unstable eigenmanifolds, and vertical reflection symmetry
  (`main.tex:692-716`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_13306

open Filter Matrix Metric Set Topology

/-! ### 1. Coexistence Equilibrium Linearization and Saddle Jacobian -/

/-- Upper-right Jacobian entry `b^* (1 - b^*) p` at the coexistence equilibrium `(b^*, a^*)`. -/
noncomputable def saddleAlpha (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  coexistX B * (1 - coexistX B) * payoffDiffA A

theorem saddleAlpha_def :
    saddleAlpha = fun A B ↦ coexistX B * (1 - coexistX B) * payoffDiffA A := by rfl
@[simp, grind =] theorem saddleAlpha_apply (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    saddleAlpha A B = coexistX B * (1 - coexistX B) * payoffDiffA A := by rfl

/-- Lower-left Jacobian entry `a^* (1 - a^*) u` at the coexistence equilibrium `(b^*, a^*)`. -/
noncomputable def saddleBeta (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  coexistY A * (1 - coexistY A) * payoffDiffB B

theorem saddleBeta_def :
    saddleBeta = fun A B ↦ coexistY A * (1 - coexistY A) * payoffDiffB B := by rfl
@[simp, grind =] theorem saddleBeta_apply (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    saddleBeta A B = coexistY A * (1 - coexistY A) * payoffDiffB B := by rfl

/-- Off-diagonal `2 × 2` saddle Jacobian matrix with `(0, 1)` entry `α` and `(1, 0)` entry `β`. -/
def saddleJacobian (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else α) else (if j = 0 then β else 0)

theorem saddleJacobian_def (α β : ℝ) : saddleJacobian α β = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else α) else (if j = 0 then β else 0) := by rfl
@[simp, grind =] theorem saddleJacobian_zero_zero (α β : ℝ) : saddleJacobian α β 0 0 = 0 := by rfl
@[simp, grind =] theorem saddleJacobian_zero_one (α β : ℝ) : saddleJacobian α β 0 1 = α := by rfl
@[simp, grind =] theorem saddleJacobian_one_zero (α β : ℝ) : saddleJacobian α β 1 0 = β := by rfl
@[simp, grind =] theorem saddleJacobian_one_one (α β : ℝ) : saddleJacobian α β 1 1 = 0 := by rfl
@[simp, grind =] theorem det_saddleJacobian (α β : ℝ) : (saddleJacobian α β).det = -(α * β) := by
  simp [Matrix.det_fin_two]
@[grind =] theorem prodMatrixCLM_saddleJacobian_apply (α β : ℝ) (p : ℝ × ℝ) :
    ODE.prodMatrixCLM (saddleJacobian α β) p = (α * p.2, β * p.1) := by
  simp [ODE.prodMatrixCLM_apply]

/-- Planar linearized saddle vector field `(α (y - E.2), β (x - E.1))` centered at `E`. -/
def linearSaddleVec (E : ℝ × ℝ) (α β : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (α * (z.2 - E.2), β * (z.1 - E.1))

theorem linearSaddleVec_def (E : ℝ × ℝ) (α β : ℝ) :
    linearSaddleVec E α β = fun z ↦ (α * (z.2 - E.2), β * (z.1 - E.1)) := by rfl
theorem linearSaddleVec_apply (E : ℝ × ℝ) (α β : ℝ) (z : ℝ × ℝ) :
    linearSaddleVec E α β z = (α * (z.2 - E.2), β * (z.1 - E.1)) := by rfl
@[simp, grind =] theorem linearSaddleVec_fst (E : ℝ × ℝ) (α β : ℝ) (z : ℝ × ℝ) :
    (linearSaddleVec E α β z).1 = α * (z.2 - E.2) := by rfl
@[simp, grind =] theorem linearSaddleVec_snd (E : ℝ × ℝ) (α β : ℝ) (z : ℝ × ℝ) :
    (linearSaddleVec E α β z).2 = β * (z.1 - E.1) := by rfl
@[simp, grind =] theorem linearSaddleVec_self (E : ℝ × ℝ) (α β : ℝ) :
    linearSaddleVec E α β E = 0 := by ext <;> simp

/-- Representation of `linearSaddleVec` via `ODE.prodMatrixCLM (saddleJacobian α β)`. -/
theorem linearSaddleVec_eq_prodMatrixCLM (E : ℝ × ℝ) (α β : ℝ) (z : ℝ × ℝ) :
    linearSaddleVec E α β z = ODE.prodMatrixCLM (saddleJacobian α β) (z - E) := by ext <;> simp

/-- `(coexistX B, coexistY A)` is an equilibrium of `bimatrixReplicatorVec A B` when
`payoffDiffA A ≠ 0` and `payoffDiffB B ≠ 0`. -/
theorem bimatrixReplicatorVec_coexist_eq_zero {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : payoffDiffA A ≠ 0) (hB : payoffDiffB B ≠ 0) :
    bimatrixReplicatorVec A B (coexistX B, coexistY A) = 0 := by
  have hy : payoffDiffA A * coexistY A - payoffThreshA A = 0 := by
    rw [coexistY_def, mul_div_cancel₀ _ hA, sub_self]
  have hx : payoffDiffB B * coexistX B - payoffThreshB B = 0 := by
    rw [coexistX_def, mul_div_cancel₀ _ hB, sub_self]
  ext <;> simp [hy, hx]

/-- Fréchet derivative of `bimatrixReplicatorVec A B` at `(coexistX B, coexistY A)` equals
`ODE.prodMatrixCLM (saddleJacobian (saddleAlpha A B) (saddleBeta A B))`. -/
theorem hasFDerivAt_bimatrixReplicatorVec_coexist {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : payoffDiffA A ≠ 0) (hB : payoffDiffB B ≠ 0) :
    HasFDerivAt (bimatrixReplicatorVec A B)
      (ODE.prodMatrixCLM (saddleJacobian (saddleAlpha A B) (saddleBeta A B)))
      (coexistX B, coexistY A) := by
  rw [funext (bimatrixReplicatorVec_def A B)]
  set z₀ : ℝ × ℝ := (coexistX B, coexistY A)
  have hy : payoffDiffA A * z₀.2 - payoffThreshA A = 0 := by
    dsimp [z₀]; rw [coexistY_def, mul_div_cancel₀ _ hA, sub_self]
  have hx : payoffDiffB B * z₀.1 - payoffThreshB B = 0 := by
    dsimp [z₀]; rw [coexistX_def, mul_div_cancel₀ _ hB, sub_self]
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ; let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h1 := (fst.hasFDerivAt.mul ((hasFDerivAt_const (1 : ℝ) z₀).sub fst.hasFDerivAt)).mul
    ((snd.hasFDerivAt.const_mul (payoffDiffA A)).sub (hasFDerivAt_const (payoffThreshA A) z₀))
  have h2 := (snd.hasFDerivAt.mul ((hasFDerivAt_const (1 : ℝ) z₀).sub snd.hasFDerivAt)).mul
    ((fst.hasFDerivAt.const_mul (payoffDiffB B)).sub (hasFDerivAt_const (payoffThreshB B) z₀))
  refine (h1.prodMk h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_) <;>
    simp [fst, snd, z₀, hy, hx, ODE.prodMatrixCLM_apply] <;> ring

/-! ### 2. Closed-Form Linearized Solutions, Eigenmanifolds, and Saddle Coordinates -/

/-- Closed-form general solution of the planar linearized saddle ODE with amplitudes `c₁, c₂`. -/
noncomputable def linearSaddleSol (E : ℝ × ℝ) (α β c₁ c₂ t : ℝ) : ℝ × ℝ :=
  (E.1 + c₁ * Real.exp (Real.sqrt (α * β) * t) * Real.sqrt α +
      c₂ * Real.exp (-Real.sqrt (α * β) * t) * Real.sqrt α,
   E.2 + c₁ * Real.exp (Real.sqrt (α * β) * t) * Real.sqrt β -
      c₂ * Real.exp (-Real.sqrt (α * β) * t) * Real.sqrt β)

theorem linearSaddleSol_def (E : ℝ × ℝ) (α β c₁ c₂ t : ℝ) : linearSaddleSol E α β c₁ c₂ t =
    (E.1 + c₁ * Real.exp (Real.sqrt (α * β) * t) * Real.sqrt α +
        c₂ * Real.exp (-Real.sqrt (α * β) * t) * Real.sqrt α,
     E.2 + c₁ * Real.exp (Real.sqrt (α * β) * t) * Real.sqrt β -
        c₂ * Real.exp (-Real.sqrt (α * β) * t) * Real.sqrt β) := by rfl
@[simp, grind =] theorem linearSaddleSol_fst (E : ℝ × ℝ) (α β c₁ c₂ t : ℝ) :
    (linearSaddleSol E α β c₁ c₂ t).1 =
      E.1 + c₁ * Real.exp (Real.sqrt (α * β) * t) * Real.sqrt α +
        c₂ * Real.exp (-Real.sqrt (α * β) * t) * Real.sqrt α := by rfl
@[simp, grind =] theorem linearSaddleSol_snd (E : ℝ × ℝ) (α β c₁ c₂ t : ℝ) :
    (linearSaddleSol E α β c₁ c₂ t).2 =
      E.2 + c₁ * Real.exp (Real.sqrt (α * β) * t) * Real.sqrt β -
        c₂ * Real.exp (-Real.sqrt (α * β) * t) * Real.sqrt β := by rfl

/-- For `0 < α, β`, `linearSaddleSol E α β c₁ c₂` solves the planar linearized saddle ODE. -/
theorem hasDerivAt_linearSaddleSol {E : ℝ × ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (c₁ c₂ t : ℝ) :
    HasDerivAt (linearSaddleSol E α β c₁ c₂)
      (linearSaddleVec E α β (linearSaddleSol E α β c₁ c₂ t)) t := by
  have hr := Real.sqrt_mul hα.le β
  have hep : HasDerivAt (fun s ↦ Real.exp (Real.sqrt (α * β) * s))
      (Real.sqrt (α * β) * Real.exp (Real.sqrt (α * β) * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (Real.sqrt (α * β))).exp
  have hem : HasDerivAt (fun s ↦ Real.exp (-Real.sqrt (α * β) * s))
      (-Real.sqrt (α * β) * Real.exp (-Real.sqrt (α * β) * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-Real.sqrt (α * β))).exp
  refine HasDerivAt.prodMk
    ((((hasDerivAt_const t E.1).add ((hep.const_mul c₁).mul_const (Real.sqrt α))).add
      ((hem.const_mul c₂).mul_const (Real.sqrt α))).congr_deriv ?_)
    ((((hasDerivAt_const t E.2).add ((hep.const_mul c₁).mul_const (Real.sqrt β))).sub
      ((hem.const_mul c₂).mul_const (Real.sqrt β))).congr_deriv ?_)
  · simp only [linearSaddleSol_snd, hr]
    linear_combination (c₁ * Real.exp (Real.sqrt α * Real.sqrt β * t) * Real.sqrt β -
      c₂ * Real.exp (-(Real.sqrt α * Real.sqrt β) * t) * Real.sqrt β) * Real.mul_self_sqrt hα.le
  · simp only [linearSaddleSol_fst, hr]
    linear_combination (c₁ * Real.exp (Real.sqrt α * Real.sqrt β * t) * Real.sqrt α +
      c₂ * Real.exp (-(Real.sqrt α * Real.sqrt β) * t) * Real.sqrt α) * Real.mul_self_sqrt hβ.le

/-- Positive eigenmanifold slope `m = √(β / α)` of a planar saddle with parameters `(α, β)`. -/
noncomputable def eigSlope (α β : ℝ) : ℝ := Real.sqrt (β / α)

theorem eigSlope_def : eigSlope = fun α β ↦ Real.sqrt (β / α) := by rfl
@[simp, grind =] theorem eigSlope_apply (α β : ℝ) : eigSlope α β = Real.sqrt (β / α) := by rfl
theorem eigSlope_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < eigSlope α β :=
  Real.sqrt_pos.mpr (div_pos hβ hα)
theorem eigSlope_eq_div_sqrt {α β : ℝ} (hβ : 0 ≤ β) :
    eigSlope α β = Real.sqrt β / Real.sqrt α := Real.sqrt_div hβ α

/-- Unstable eigenmanifold line `W^u(E) = {z | z.2 - E.2 = m (z.1 - E.1)}` of slope `m`. -/
def unstableManifold (E : ℝ × ℝ) (m : ℝ) : Set (ℝ × ℝ) := {z | z.2 - E.2 = m * (z.1 - E.1)}

theorem unstableManifold_def (E : ℝ × ℝ) (m : ℝ) :
    unstableManifold E m = {z | z.2 - E.2 = m * (z.1 - E.1)} := by rfl
@[simp, grind =] theorem mem_unstableManifold_iff {E : ℝ × ℝ} {m : ℝ} {z : ℝ × ℝ} :
    z ∈ unstableManifold E m ↔ z.2 - E.2 = m * (z.1 - E.1) := by rfl
theorem self_mem_unstableManifold (E : ℝ × ℝ) (m : ℝ) :
    E ∈ unstableManifold E m := by simp

/-- Stable eigenmanifold line `W^s(E) = {z | z.2 - E.2 = -m (z.1 - E.1)}` of slope `-m`. -/
def stableManifold (E : ℝ × ℝ) (m : ℝ) : Set (ℝ × ℝ) := {z | z.2 - E.2 = -m * (z.1 - E.1)}

theorem stableManifold_def (E : ℝ × ℝ) (m : ℝ) :
    stableManifold E m = {z | z.2 - E.2 = -m * (z.1 - E.1)} := by rfl
@[simp, grind =] theorem mem_stableManifold_iff {E : ℝ × ℝ} {m : ℝ} {z : ℝ × ℝ} :
    z ∈ stableManifold E m ↔ z.2 - E.2 = -m * (z.1 - E.1) := by rfl
theorem self_mem_stableManifold (E : ℝ × ℝ) (m : ℝ) : E ∈ stableManifold E m := by simp

/-- Reflection `(x, y) ↦ (2 E.1 - x, y)` across the vertical line `x = E.1` through `E`. -/
def reflectVertical (E : ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (2 * E.1 - z.1, z.2)

theorem reflectVertical_def (E : ℝ × ℝ) :
    reflectVertical E = fun z ↦ (2 * E.1 - z.1, z.2) := by rfl
@[simp, grind =] theorem reflectVertical_apply (E : ℝ × ℝ) (z : ℝ × ℝ) :
    reflectVertical E z = (2 * E.1 - z.1, z.2) := by rfl
theorem reflectVertical_reflectVertical (E : ℝ × ℝ) (z : ℝ × ℝ) :
    reflectVertical E (reflectVertical E z) = z := by ext <;> simp

/-- Vertical reflection `(x, y) ↦ (2 E.1 - x, y)` swaps `unstableManifold E m` and
`stableManifold E m`. -/
theorem image_reflectVertical_manifolds (E : ℝ × ℝ) (m : ℝ) :
    reflectVertical E '' unstableManifold E m = stableManifold E m ∧
      reflectVertical E '' stableManifold E m = unstableManifold E m := by
  have h1 : ∀ z, reflectVertical E z ∈ stableManifold E m ↔ z ∈ unstableManifold E m := fun z ↦ by
    simp only [mem_unstableManifold_iff, mem_stableManifold_iff, reflectVertical_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 : ∀ z, reflectVertical E z ∈ unstableManifold E m ↔ z ∈ stableManifold E m := fun z ↦ by
    simpa using (h1 (reflectVertical E z)).symm
  exact ⟨Set.ext fun z ↦ ⟨by rintro ⟨w, hw, rfl⟩; exact (h1 w).mpr hw,
      fun hz ↦ ⟨reflectVertical E z, (h2 z).mpr hz, reflectVertical_reflectVertical E z⟩⟩,
    Set.ext fun z ↦ ⟨by rintro ⟨w, hw, rfl⟩; exact (h2 w).mpr hw,
      fun hz ↦ ⟨reflectVertical E z, (h1 z).mpr hz, reflectVertical_reflectVertical E z⟩⟩⟩

/-- Contracting saddle coordinate `(z.2 - E.2) - m * (z.1 - E.1)` (zero on `W^u(E)`). -/
def saddleS (E : ℝ × ℝ) (m : ℝ) (z : ℝ × ℝ) : ℝ := (z.2 - E.2) - m * (z.1 - E.1)

theorem saddleS_def (E : ℝ × ℝ) (m : ℝ) :
    saddleS E m = fun z ↦ (z.2 - E.2) - m * (z.1 - E.1) := by rfl
@[simp, grind =] theorem saddleS_apply (E : ℝ × ℝ) (m : ℝ) (z : ℝ × ℝ) :
    saddleS E m z = (z.2 - E.2) - m * (z.1 - E.1) := by rfl
theorem saddleS_self (E : ℝ × ℝ) (m : ℝ) : saddleS E m E = 0 := by simp
theorem saddleS_add_smul_sub (E : ℝ × ℝ) (m r : ℝ) (z : ℝ × ℝ) :
    saddleS E m (E + r • (z - E)) = r * saddleS E m z := by simp; ring

/-- Expanding saddle coordinate `(z.2 - E.2) + m * (z.1 - E.1)` (zero on `W^s(E)`). -/
def saddleU (E : ℝ × ℝ) (m : ℝ) (z : ℝ × ℝ) : ℝ := (z.2 - E.2) + m * (z.1 - E.1)

theorem saddleU_def (E : ℝ × ℝ) (m : ℝ) :
    saddleU E m = fun z ↦ (z.2 - E.2) + m * (z.1 - E.1) := by rfl
@[simp, grind =] theorem saddleU_apply (E : ℝ × ℝ) (m : ℝ) (z : ℝ × ℝ) :
    saddleU E m z = (z.2 - E.2) + m * (z.1 - E.1) := by rfl
theorem saddleU_self (E : ℝ × ℝ) (m : ℝ) : saddleU E m E = 0 := by simp
theorem saddleU_add_smul_sub (E : ℝ × ℝ) (m r : ℝ) (z : ℝ × ℝ) :
    saddleU E m (E + r • (z - E)) = r * saddleU E m z := by simp; ring

theorem mem_unstableManifold_iff_saddleS_eq_zero {E : ℝ × ℝ} {m : ℝ} {z : ℝ × ℝ} :
    z ∈ unstableManifold E m ↔ saddleS E m z = 0 := by simp [sub_eq_zero]
theorem mem_stableManifold_iff_saddleU_eq_zero {E : ℝ × ℝ} {m : ℝ} {z : ℝ × ℝ} :
    z ∈ stableManifold E m ↔ saddleU E m z = 0 := by simp [add_eq_zero_iff_eq_neg]

theorem ext_of_saddleS_saddleU {E : ℝ × ℝ} {m : ℝ} (hm : m ≠ 0) {z₁ z₂ : ℝ × ℝ}
    (hs : saddleS E m z₁ = saddleS E m z₂) (hu : saddleU E m z₁ = saddleU E m z₂) : z₁ = z₂ := by
  simp only [saddleS_apply, saddleU_apply] at hs hu
  have hdx : m * (z₁.1 - z₂.1) = 0 := by linarith
  ext
  · linarith [(mul_eq_zero.mp hdx).resolve_left hm]
  · linarith

/-- Fundamental algebraic identities relating `eigSlope α β`, `α`, `β`, and `√(α β)`. -/
theorem eigSlope_identities {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    eigSlope α β * α = Real.sqrt (α * β) ∧ Real.sqrt (α * β) * eigSlope α β = β := by
  have hsα := (Real.sqrt_pos.mpr hα).ne'
  rw [eigSlope_eq_div_sqrt hβ.le, Real.sqrt_mul hα.le β]
  refine ⟨?_, ?_⟩
  · calc Real.sqrt β / Real.sqrt α * α
        = Real.sqrt β / Real.sqrt α * (Real.sqrt α ^ 2) := by rw [Real.sq_sqrt hα.le]
      _ = Real.sqrt α * Real.sqrt β := by field_simp [hsα]
  · calc Real.sqrt α * Real.sqrt β * (Real.sqrt β / Real.sqrt α)
        = Real.sqrt β ^ 2 := by field_simp [hsα]
      _ = β := Real.sq_sqrt hβ.le

/-- Along any curve solving `HasDerivAt γ (linearSaddleVec E α β (γ t)) t`, `saddleS` decays at
rate `-√(α β)`. -/
theorem hasDerivAt_saddleS_of_hasDerivAt {E : ℝ × ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {γ : ℝ → ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ (linearSaddleVec E α β (γ t)) t) :
    HasDerivAt (fun s ↦ saddleS E (eigSlope α β) (γ s))
      (-Real.sqrt (α * β) * saddleS E (eigSlope α β) (γ t)) t := by
  obtain ⟨hmα, hrm⟩ := eigSlope_identities hα hβ
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ).sub_const E.1
  have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ).sub_const E.2
  exact (h2.sub (h1.const_mul (eigSlope α β))).congr_deriv (by
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      linearSaddleVec_fst, linearSaddleVec_snd, saddleS_apply]
    linear_combination ((γ t).1 - E.1) * hrm.symm - ((γ t).2 - E.2) * hmα)

/-- Along any curve solving `HasDerivAt γ (linearSaddleVec E α β (γ t)) t`, `saddleU` grows at
rate `+√(α β)`. -/
theorem hasDerivAt_saddleU_of_hasDerivAt {E : ℝ × ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {γ : ℝ → ℝ × ℝ} {t : ℝ} (hγ : HasDerivAt γ (linearSaddleVec E α β (γ t)) t) :
    HasDerivAt (fun s ↦ saddleU E (eigSlope α β) (γ s))
      (Real.sqrt (α * β) * saddleU E (eigSlope α β) (γ t)) t := by
  obtain ⟨hmα, hrm⟩ := eigSlope_identities hα hβ
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ).sub_const E.1
  have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hγ).sub_const E.2
  exact (h2.add (h1.const_mul (eigSlope α β))).congr_deriv (by
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      linearSaddleVec_fst, linearSaddleVec_snd, saddleU_apply]
    linear_combination ((γ t).1 - E.1) * hrm.symm + ((γ t).2 - E.2) * hmα)

private lemma eq_exp_mul_of_hasDerivAt_all {u : ℝ → ℝ} {r : ℝ}
    (hu : ∀ t, HasDerivAt u (r * u t) t) (t : ℝ) : u t = Real.exp (r * t) * u 0 := by
  have hg : ∀ s, HasDerivAt (fun x ↦ Real.exp (-r * x) * u x) 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun x ↦ Real.exp (-r * x)) (-r * Real.exp (-r * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-r)).exp
    exact (hexp.mul (hu s)).congr_deriv (by ring)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at hconst
  rw [← hconst, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]

/-- Completeness and uniqueness of `linearSaddleSol`: for `0 < α, β`, every global solution of
the linearized saddle ODE equals `linearSaddleSol E α β c.1 c.2` for a unique `c : ℝ × ℝ`. -/
theorem existsUnique_eq_linearSaddleSol {E : ℝ × ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {γ : ℝ → ℝ × ℝ} (hγ : ∀ t, HasDerivAt γ (linearSaddleVec E α β (γ t)) t) :
    ∃! c : ℝ × ℝ, γ = linearSaddleSol E α β c.1 c.2 := by
  have hsα := (Real.sqrt_pos.mpr hα).ne'; have hsβ := (Real.sqrt_pos.mpr hβ).ne'
  let c₁ := (((γ 0).1 - E.1) / Real.sqrt α + ((γ 0).2 - E.2) / Real.sqrt β) / 2
  let c₂ := (((γ 0).1 - E.1) / Real.sqrt α - ((γ 0).2 - E.2) / Real.sqrt β) / 2
  refine ⟨(c₁, c₂), ?_, ?_⟩
  · have hsol := hasDerivAt_linearSaddleSol (E := E) hα hβ c₁ c₂
    have h0 : linearSaddleSol E α β c₁ c₂ 0 = γ 0 := by
      ext <;> simp only [linearSaddleSol_fst, linearSaddleSol_snd, mul_zero,
        Real.exp_zero, mul_one, c₁, c₂] <;> field_simp [hsα, hsβ] <;> ring
    ext t : 1; refine ext_of_saddleS_saddleU (E := E) (eigSlope_pos hα hβ).ne' ?_ ?_
    · rw [eq_exp_mul_of_hasDerivAt_all (fun s ↦ hasDerivAt_saddleS_of_hasDerivAt hα hβ (hγ s)),
        eq_exp_mul_of_hasDerivAt_all
          (fun s ↦ hasDerivAt_saddleS_of_hasDerivAt hα hβ (hsol s)), h0]
    · rw [eq_exp_mul_of_hasDerivAt_all (fun s ↦ hasDerivAt_saddleU_of_hasDerivAt hα hβ (hγ s)),
        eq_exp_mul_of_hasDerivAt_all
          (fun s ↦ hasDerivAt_saddleU_of_hasDerivAt hα hβ (hsol s)), h0]
  · rintro ⟨d₁, d₂⟩ hd
    have h1 := congrArg Prod.fst (congrFun hd 0); have h2 := congrArg Prod.snd (congrFun hd 0)
    simp only [linearSaddleSol_fst, linearSaddleSol_snd, mul_zero,
      Real.exp_zero, mul_one] at h1 h2
    have hsum : d₁ + d₂ = ((γ 0).1 - E.1) / Real.sqrt α := by rw [eq_div_iff hsα]; linarith
    have hdiff : d₁ - d₂ = ((γ 0).2 - E.2) / Real.sqrt β := by rw [eq_div_iff hsβ]; linarith
    ext <;> dsimp [c₁, c₂] <;> linarith

/-- Autonomous flow map of the planar linearized saddle system centered at `E`. -/
noncomputable def linearSaddleFlow (E : ℝ × ℝ) (α β t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let r := Real.sqrt (α * β)
  (E.1 + Real.cosh (r * t) * (z.1 - E.1) +
      (Real.sqrt α / Real.sqrt β) * Real.sinh (r * t) * (z.2 - E.2),
   E.2 + (Real.sqrt β / Real.sqrt α) * Real.sinh (r * t) * (z.1 - E.1) +
      Real.cosh (r * t) * (z.2 - E.2))

theorem linearSaddleFlow_def (E : ℝ × ℝ) (α β t : ℝ) (z : ℝ × ℝ) : linearSaddleFlow E α β t z =
    (E.1 + Real.cosh (Real.sqrt (α * β) * t) * (z.1 - E.1) +
        (Real.sqrt α / Real.sqrt β) * Real.sinh (Real.sqrt (α * β) * t) * (z.2 - E.2),
     E.2 + (Real.sqrt β / Real.sqrt α) * Real.sinh (Real.sqrt (α * β) * t) * (z.1 - E.1) +
        Real.cosh (Real.sqrt (α * β) * t) * (z.2 - E.2)) := by rfl
@[simp, grind =] theorem linearSaddleFlow_zero (E : ℝ × ℝ) (α β : ℝ) (z : ℝ × ℝ) :
    linearSaddleFlow E α β 0 z = z := by ext <;> simp [linearSaddleFlow_def]
@[simp, grind =] theorem linearSaddleFlow_self (E : ℝ × ℝ) (α β t : ℝ) :
    linearSaddleFlow E α β t E = E := by ext <;> simp [linearSaddleFlow_def]

theorem continuous_linearSaddleFlow (E : ℝ × ℝ) (α β : ℝ) :
    Continuous (fun p : ℝ × (ℝ × ℝ) ↦ linearSaddleFlow E α β p.1 p.2) := by
  simp only [linearSaddleFlow_def]; fun_prop

theorem linearSaddleFlow_eq_linearSaddleSol {E : ℝ × ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (t : ℝ) (z : ℝ × ℝ) :
    linearSaddleFlow E α β t z = linearSaddleSol E α β
      (((z.1 - E.1) / Real.sqrt α + (z.2 - E.2) / Real.sqrt β) / 2)
      (((z.1 - E.1) / Real.sqrt α - (z.2 - E.2) / Real.sqrt β) / 2) t := by
  have hsα := (Real.sqrt_pos.mpr hα).ne'; have hsβ := (Real.sqrt_pos.mpr hβ).ne'
  rw [linearSaddleFlow_def]
  ext <;> simp only [linearSaddleSol_fst, linearSaddleSol_snd, Real.cosh_eq, Real.sinh_eq,
    neg_mul] <;> field_simp [hsα, hsβ] <;> ring

theorem hasDerivAt_linearSaddleFlow {E : ℝ × ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (z : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ linearSaddleFlow E α β s z)
      (linearSaddleVec E α β (linearSaddleFlow E α β t z)) t := by
  rw [funext fun s ↦ linearSaddleFlow_eq_linearSaddleSol hα hβ s z,
    linearSaddleFlow_eq_linearSaddleSol hα hβ t z]
  exact hasDerivAt_linearSaddleSol hα hβ _ _ t

/-- Exact exponential contraction of `saddleS` under `linearSaddleFlow`. -/
theorem saddleS_linearSaddleFlow {E : ℝ × ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (t : ℝ) (z : ℝ × ℝ) :
    saddleS E (eigSlope α β) (linearSaddleFlow E α β t z) =
      Real.exp (-Real.sqrt (α * β) * t) * saddleS E (eigSlope α β) z := by
  simpa using eq_exp_mul_of_hasDerivAt_all
    (fun s ↦ hasDerivAt_saddleS_of_hasDerivAt hα hβ (hasDerivAt_linearSaddleFlow hα hβ z s)) t

/-- Exact exponential expansion of `saddleU` under `linearSaddleFlow`. -/
theorem saddleU_linearSaddleFlow {E : ℝ × ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (t : ℝ) (z : ℝ × ℝ) :
    saddleU E (eigSlope α β) (linearSaddleFlow E α β t z) =
      Real.exp (Real.sqrt (α * β) * t) * saddleU E (eigSlope α β) z := by
  simpa using eq_exp_mul_of_hasDerivAt_all
    (fun s ↦ hasDerivAt_saddleU_of_hasDerivAt hα hβ (hasDerivAt_linearSaddleFlow hα hβ z s)) t

/-- Conservation of the hyperbolic saddle product `saddleS * saddleU` along `linearSaddleFlow`. -/
theorem saddleS_mul_saddleU_linearSaddleFlow {E : ℝ × ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (t : ℝ) (z : ℝ × ℝ) :
    saddleS E (eigSlope α β) (linearSaddleFlow E α β t z) *
        saddleU E (eigSlope α β) (linearSaddleFlow E α β t z) =
      saddleS E (eigSlope α β) z * saddleU E (eigSlope α β) z := by
  rw [saddleS_linearSaddleFlow hα hβ, saddleU_linearSaddleFlow hα hβ]
  have h1 : Real.exp (-Real.sqrt (α * β) * t) * Real.exp (Real.sqrt (α * β) * t) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-Real.sqrt (α * β) * t) * saddleS E (eigSlope α β) z *
        (Real.exp (Real.sqrt (α * β) * t) * saddleU E (eigSlope α β) z)
      = (Real.exp (-Real.sqrt (α * β) * t) * Real.exp (Real.sqrt (α * β) * t)) *
        (saddleS E (eigSlope α β) z * saddleU E (eigSlope α β) z) := by ring
    _ = saddleS E (eigSlope α β) z * saddleU E (eigSlope α β) z := by rw [h1, one_mul]

/-- One-parameter group law for `linearSaddleFlow`. -/
theorem linearSaddleFlow_add {E : ℝ × ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (s t : ℝ) (z : ℝ × ℝ) :
    linearSaddleFlow E α β (s + t) z = linearSaddleFlow E α β s (linearSaddleFlow E α β t z) := by
  refine ext_of_saddleS_saddleU (E := E) (eigSlope_pos hα hβ).ne' ?_ ?_ <;>
    [rw [saddleS_linearSaddleFlow hα hβ, saddleS_linearSaddleFlow hα hβ,
         saddleS_linearSaddleFlow hα hβ];
     rw [saddleU_linearSaddleFlow hα hβ, saddleU_linearSaddleFlow hα hβ,
         saddleU_linearSaddleFlow hα hβ]] <;>
    rw [← mul_assoc, ← Real.exp_add] <;> ring_nf

theorem linearSaddleFlow_ne_self {E : ℝ × ℝ} {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : t ≠ 0) {z : ℝ × ℝ} (hz : z ≠ E) : linearSaddleFlow E α β t z ≠ z := by
  intro heq
  have hr := mul_ne_zero (Real.sqrt_pos.mpr (mul_pos hα hβ)).ne' ht
  have hs := saddleS_linearSaddleFlow (E := E) hα hβ t z
  have hu := saddleU_linearSaddleFlow (E := E) hα hβ t z; rw [heq] at hs hu
  have hsmul : (Real.exp (-Real.sqrt (α * β) * t) - 1) * saddleS E (eigSlope α β) z = 0 := by
    linarith
  have humul : (Real.exp (Real.sqrt (α * β) * t) - 1) * saddleU E (eigSlope α β) z = 0 := by
    linarith
  have hs0 : saddleS E (eigSlope α β) z = 0 := (mul_eq_zero.mp hsmul).resolve_left
    (sub_ne_zero.mpr (by rw [ne_eq, Real.exp_eq_one_iff, neg_mul, neg_eq_zero]; exact hr))
  have hu0 : saddleU E (eigSlope α β) z = 0 := (mul_eq_zero.mp humul).resolve_left
    (sub_ne_zero.mpr (by rw [ne_eq, Real.exp_eq_one_iff]; exact hr))
  exact hz (ext_of_saddleS_saddleU (E := E) (eigSlope_pos hα hβ).ne'
    (hs0.trans (saddleS_self E _).symm) (hu0.trans (saddleU_self E _).symm))

/-- Along `unstableManifold E (eigSlope α β)`, `linearSaddleFlow` scales `z - E` by
`exp(√(α β) t)`. -/
theorem linearSaddleFlow_of_mem_unstableManifold {E : ℝ × ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ unstableManifold E (eigSlope α β)) (t : ℝ) :
    linearSaddleFlow E α β t z = E + Real.exp (Real.sqrt (α * β) * t) • (z - E) := by
  have hs0 := mem_unstableManifold_iff_saddleS_eq_zero.mp hz
  refine ext_of_saddleS_saddleU (E := E) (eigSlope_pos hα hβ).ne' ?_ ?_
  · rw [saddleS_linearSaddleFlow hα hβ, saddleS_add_smul_sub, hs0, mul_zero, mul_zero]
  · rw [saddleU_linearSaddleFlow hα hβ, saddleU_add_smul_sub]

/-- Along `stableManifold E (eigSlope α β)`, `linearSaddleFlow` scales `z - E` by
`exp(-√(α β) t)`. -/
theorem linearSaddleFlow_of_mem_stableManifold {E : ℝ × ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ stableManifold E (eigSlope α β)) (t : ℝ) :
    linearSaddleFlow E α β t z = E + Real.exp (-Real.sqrt (α * β) * t) • (z - E) := by
  have hu0 := mem_stableManifold_iff_saddleU_eq_zero.mp hz
  refine ext_of_saddleS_saddleU (E := E) (eigSlope_pos hα hβ).ne' ?_ ?_
  · rw [saddleS_linearSaddleFlow hα hβ, saddleS_add_smul_sub]
  · rw [saddleU_linearSaddleFlow hα hβ, saddleU_add_smul_sub, hu0, mul_zero, mul_zero]

/-- Exponential divergence `‖linearSaddleFlow E α β t z - E‖ → +∞` along `unstableManifold` for
`z ≠ E`. -/
theorem tendsto_norm_linearSaddleFlow_atTop_of_mem_unstableManifold {E : ℝ × ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ}
    (hz : z ∈ unstableManifold E (eigSlope α β)) (hne : z ≠ E) :
    Tendsto (fun t ↦ ‖linearSaddleFlow E α β t z - E‖) atTop atTop := by
  rw [show (fun t ↦ ‖linearSaddleFlow E α β t z - E‖) =
      fun t ↦ Real.exp (Real.sqrt (α * β) * t) * ‖z - E‖ from funext fun t ↦ by
    rw [linearSaddleFlow_of_mem_unstableManifold hα hβ hz t, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]]
  exact (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr (mul_pos hα hβ)))).atTop_mul_const
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne))

/-- Exponential convergence `linearSaddleFlow E α β t z → E` along `stableManifold`. -/
theorem tendsto_linearSaddleFlow_atTop_of_mem_stableManifold {E : ℝ × ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {z : ℝ × ℝ} (hz : z ∈ stableManifold E (eigSlope α β)) :
    Tendsto (fun t ↦ linearSaddleFlow E α β t z) atTop (𝓝 E) := by
  rw [funext fun t ↦ linearSaddleFlow_of_mem_stableManifold hα hβ hz t]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-Real.sqrt (α * β) * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr (mul_pos hα hβ)))
  simpa using tendsto_const_nhds.add (hexp.smul_const (z - E))


end Papers.arxiv_2208_13306
