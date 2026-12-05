module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. B. Watson, Z. E. Musielak, "On The
   Physical Non-Equivalence of Chiral Bases", arXiv:2211.16411 (v1),
   https://arxiv.org/abs/2211.16411. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16411.DiracAlgebra
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Dirac Equation, Chiral Dirac Equation, and Plane-Wave Spinors

This module defines spacetime spinor fields `SpinorField`, directional partial derivatives
`partialDeriv`, the Dirac operator `diracOp`, the Chiral Dirac operator `chiralDiracOp`, solution
predicates `SolvesDirac` and `SolvesCDE`, the unitary equivalence under `chiralRotation`, the
Feynman slash operator `slash`, plane waves `planeWavePlus` and `planeWaveMinus`, and explicit
Dirac and chiral plane-wave spinor solutions `diracSpinorU`, `diracSpinorV`, `chiralSpinorU`, and
`chiralSpinorV`, all under standard Lean axioms.

## Main declarations

* `SpinorField`, `partialDeriv`, `partialDeriv_const`, `partialDeriv_mulVec_const`
* `diracOp`, `chiralDiracOp`, `SolvesDirac`, `SolvesCDE`, `solvesCDE_zero_iff`
* `chiralDiracOp_chiralRotation`, `solvesCDE_chiralRotation_iff`,
  `solvesDirac_chiralRotation_neg_iff`
* `slash`, `planeWavePlus`, `planeWaveMinus`, `solvesDirac_planeWavePlus_iff`,
  `solvesDirac_planeWaveMinus_iff`, `solvesCDE_planeWavePlus_iff`, `solvesCDE_planeWaveMinus_iff`
* `onShellEnergy`, `onShellMomentum`, `diracSpinorU`, `diracSpinorV`, `γ5_mulVec_diracSpinorU`,
  `slash_mulVec_diracSpinorU`, `slash_mulVec_diracSpinorV`, `psiPlus0`, `psiMinus0`
* `chiralSpinorU`, `chiralSpinorV`, `chiralSpinorU_eq_chiralRotation`,
  `chiralSpinorV_eq_chiralRotation`, `psiPlusAlpha`, `psiMinusAlpha`

## Source correspondence

* Section 2 (, `main.tex:44-50`, `arXiv:2211.16411v1`): `chiralDiracOp`,
  `SolvesCDE`, and the `α = 0` reduction `solvesCDE_zero_iff`.
* Section 3 (`main.tex:84-118`, `arXiv:2211.16411v1`): `diracOp`, `SolvesDirac`, unitary
  intertwining `solvesCDE_chiralRotation_iff`, and plane-wave solutions `psiPlus0`, `psiMinus0`,
  `psiPlusAlpha`, `psiMinusAlpha`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_16411

open Matrix

/-! ## Spinor fields and partial derivatives -/

/-- A 4-component complex Dirac spinor field on 4-dimensional Minkowski spacetime. -/
abbrev SpinorField := (Fin 4 → ℝ) → (Fin 4 → ℂ)

/-- Partial derivative `∂_μ ψ(x)` of a spinor field along the `μ`-th spacetime coordinate. -/
noncomputable def partialDeriv (μ : Fin 4) (ψ : SpinorField) (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  fderiv ℝ ψ x (Pi.single μ 1)

/-- Unapplied defining equation for `partialDeriv`. -/
theorem partialDeriv_def :
    partialDeriv = fun μ ψ x ↦ fderiv ℝ ψ x (Pi.single μ 1) := by rfl

/-- Evaluation of `partialDeriv`. -/
theorem partialDeriv_apply (μ : Fin 4) (ψ : SpinorField) (x : Fin 4 → ℝ) :
    partialDeriv μ ψ x = fderiv ℝ ψ x (Pi.single μ 1) := by rfl

/-- Partial derivatives of a constant spinor field vanish. -/
@[simp]
theorem partialDeriv_const (μ : Fin 4) (v : Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun _ ↦ v) x = 0 := by
  simp [partialDeriv_apply]

private noncomputable def mulVecCLM (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (Fin 4 → ℂ) →L[ℝ] (Fin 4 → ℂ) where
  toFun v := A *ᵥ v
  map_add' x y := Matrix.mulVec_add A x y
  map_smul' r x := by
    ext i
    simp only [RingHom.id_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  cont := by
    refine continuous_pi fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

@[simp]
private theorem mulVecCLM_apply (A : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    mulVecCLM A v = A *ᵥ v := rfl

private noncomputable def phaseCLM (z : ℂ) (p : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℂ where
  toFun y := z * (minkowskiInner p y : ℂ)
  map_add' x y := by rw [minkowskiInner_add_right, Complex.ofReal_add, mul_add]
  map_smul' c x := by
    rw [RingHom.id_apply, minkowskiInner_smul_right, Complex.ofReal_mul, Complex.real_smul]
    ring
  cont := by
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    simp only [minkowskiInner_def]
    exact continuous_finsetSum _ fun μ _ ↦ continuous_const.mul (continuous_apply μ)

@[simp]
private theorem phaseCLM_apply (z : ℂ) (p y : Fin 4 → ℝ) :
    phaseCLM z p y = z * (minkowskiInner p y : ℂ) := rfl

private theorem phaseCLM_single (z : ℂ) (p : Fin 4 → ℝ) (μ : Fin 4) :
    phaseCLM z p (Pi.single μ 1) = z * ((minkowskiDiag μ * p μ : ℝ) : ℂ) := by
  rw [phaseCLM_apply, minkowskiInner_apply]
  have hsum :
      (∑ ν : Fin 4, minkowskiDiag ν * p ν * (Pi.single μ 1 : Fin 4 → ℝ) ν) =
        minkowskiDiag μ * p μ := by
    rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν
      simp [Pi.single_eq_of_ne hν]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ μ))
  rw [hsum]

private noncomputable def smulConstCLM (w : Fin 4 → ℂ) : ℂ →L[ℝ] (Fin 4 → ℂ) where
  toFun c := c • w
  map_add' a b := add_smul a b w
  map_smul' r a := by
    rw [RingHom.id_apply, smul_assoc]
  cont := continuous_id.smul continuous_const

@[simp]
private theorem smulConstCLM_apply (w : Fin 4 → ℂ) (c : ℂ) : smulConstCLM w c = c • w := rfl

/-- Left multiplication by a constant complex matrix preserves differentiability at a point. -/
theorem differentiableAt_mulVec_const (A : Matrix (Fin 4) (Fin 4) ℂ) {ψ : SpinorField}
    {x : Fin 4 → ℝ} (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y ↦ A *ᵥ ψ y) x :=
  ((mulVecCLM A).hasFDerivAt.comp x hψ.hasFDerivAt).differentiableAt

/-- Left multiplication by a constant complex matrix preserves global differentiability. -/
theorem differentiable_mulVec_const (A : Matrix (Fin 4) (Fin 4) ℂ) {ψ : SpinorField}
    (hψ : Differentiable ℝ ψ) :
    Differentiable ℝ (fun y ↦ A *ᵥ ψ y) :=
  fun x ↦ differentiableAt_mulVec_const A (hψ x)

/-- Chiral rotation preserves global differentiability of spinor fields. -/
theorem differentiable_chiralRotation_mulVec_iff (d : DiracMatrices) (α : ℝ)
    (ψ : SpinorField) :
    Differentiable ℝ (fun y ↦ chiralRotation d α *ᵥ ψ y) ↔ Differentiable ℝ ψ := by
  constructor
  · intro h
    have hinv :
        (fun y ↦ chiralRotation d (-α) *ᵥ (chiralRotation d α *ᵥ ψ y)) = ψ := by
      ext y i
      rw [Matrix.mulVec_mulVec, chiralRotation_neg_mul, Matrix.one_mulVec]
    rw [← hinv]
    exact differentiable_mulVec_const (chiralRotation d (-α)) h
  · exact fun h ↦ differentiable_mulVec_const (chiralRotation d α) h

/-- Partial derivatives commute with left multiplication by a constant matrix. -/
theorem partialDeriv_mulVec_const (A : Matrix (Fin 4) (Fin 4) ℂ) {ψ : SpinorField}
    {x : Fin 4 → ℝ} (hψ : DifferentiableAt ℝ ψ x) (μ : Fin 4) :
    partialDeriv μ (fun y ↦ A *ᵥ ψ y) x = A *ᵥ partialDeriv μ ψ x := by
  have hf :
      HasFDerivAt (fun y ↦ A *ᵥ ψ y) ((mulVecCLM A).comp (fderiv ℝ ψ x)) x :=
    (mulVecCLM A).hasFDerivAt.comp x hψ.hasFDerivAt
  rw [partialDeriv_apply, hf.fderiv, ContinuousLinearMap.comp_apply, mulVecCLM_apply,
    ← partialDeriv_apply]

private theorem hasFDerivAt_smul_planeWave (z : ℂ) (p : Fin 4 → ℝ) (w : Fin 4 → ℂ)
    (x : Fin 4 → ℝ) :
    HasFDerivAt (fun y ↦ Complex.exp (z * (minkowskiInner p y : ℂ)) • w)
      ((smulConstCLM w).comp (Complex.exp (z * (minkowskiInner p x : ℂ)) • phaseCLM z p)) x := by
  have hexp :
      HasFDerivAt (fun y ↦ Complex.exp (z * (minkowskiInner p y : ℂ)))
        (Complex.exp (z * (minkowskiInner p x : ℂ)) • phaseCLM z p) x :=
    (phaseCLM z p).hasFDerivAt.cexp
  exact (smulConstCLM w).hasFDerivAt.comp x hexp

/-- Exponential plane-wave spinor fields are everywhere differentiable. -/
theorem differentiable_smul_planeWave (z : ℂ) (p : Fin 4 → ℝ) (w : Fin 4 → ℂ) :
    Differentiable ℝ (fun y ↦ Complex.exp (z * (minkowskiInner p y : ℂ)) • w) :=
  fun x ↦ (hasFDerivAt_smul_planeWave z p w x).differentiableAt

/-- Partial derivative of an exponential plane-wave spinor field `exp (z (p ⋅ x)) • w`. -/
theorem partialDeriv_smul_planeWave (z : ℂ) (p : Fin 4 → ℝ) (w : Fin 4 → ℂ)
    (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ Complex.exp (z * (minkowskiInner p y : ℂ)) • w) x =
      (z * ((minkowskiDiag μ * p μ : ℝ) : ℂ) *
        Complex.exp (z * (minkowskiInner p x : ℂ))) • w := by
  rw [partialDeriv_apply, (hasFDerivAt_smul_planeWave z p w x).fderiv,
    ContinuousLinearMap.comp_apply, smul_apply, phaseCLM_single,
    smulConstCLM_apply, smul_eq_mul]
  congr 1
  ring

/-! ## The Dirac and Chiral Dirac operators -/

/-- The free Dirac differential operator `(i γ^μ ∂_μ - m) ψ(x)`. -/
noncomputable def diracOp (d : DiracMatrices) (m : ℝ) (ψ : SpinorField)
    (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  Complex.I • (∑ μ : Fin 4, d.γ μ *ᵥ partialDeriv μ ψ x) - (m : ℂ) • ψ x

/-- Unapplied defining equation for `diracOp`. -/
theorem diracOp_def :
    diracOp = fun (d : DiracMatrices) (m : ℝ) (ψ : SpinorField) (x : Fin 4 → ℝ) ↦
      Complex.I • (∑ μ : Fin 4, d.γ μ *ᵥ partialDeriv μ ψ x) - (m : ℂ) • ψ x := by rfl

/-- Evaluation of `diracOp`. -/
@[simp]
theorem diracOp_apply (d : DiracMatrices) (m : ℝ) (ψ : SpinorField) (x : Fin 4 → ℝ) :
    diracOp d m ψ x =
      Complex.I • (∑ μ : Fin 4, d.γ μ *ᵥ partialDeriv μ ψ x) - (m : ℂ) • ψ x := by rfl

/-- The Chiral Dirac differential operator `(i γ^μ ∂_μ - m exp (-i α γ⁵)) ψ(x)`. -/
noncomputable def chiralDiracOp (d : DiracMatrices) (m α : ℝ) (ψ : SpinorField)
    (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  Complex.I • (∑ μ : Fin 4, d.γ μ *ᵥ partialDeriv μ ψ x) -
    (m : ℂ) • (chiralFactor d α *ᵥ ψ x)

/-- Unapplied defining equation for `chiralDiracOp`. -/
theorem chiralDiracOp_def :
    chiralDiracOp = fun (d : DiracMatrices) (m α : ℝ) (ψ : SpinorField) (x : Fin 4 → ℝ) ↦
      Complex.I • (∑ μ : Fin 4, d.γ μ *ᵥ partialDeriv μ ψ x) -
        (m : ℂ) • (chiralFactor d α *ᵥ ψ x) := by rfl

/-- Evaluation of `chiralDiracOp`. -/
@[simp]
theorem chiralDiracOp_apply (d : DiracMatrices) (m α : ℝ) (ψ : SpinorField) (x : Fin 4 → ℝ) :
    chiralDiracOp d m α ψ x =
      Complex.I • (∑ μ : Fin 4, d.γ μ *ᵥ partialDeriv μ ψ x) -
        (m : ℂ) • (chiralFactor d α *ᵥ ψ x) := by rfl

/-- At chiral angle `α = 0`, `chiralDiracOp` reduces to `diracOp`. -/
theorem chiralDiracOp_zero (d : DiracMatrices) (m : ℝ) (ψ : SpinorField) (x : Fin 4 → ℝ) :
    chiralDiracOp d m 0 ψ x = diracOp d m ψ x := by
  simp [chiralDiracOp_apply, diracOp_apply]

/-- `2π`-periodicity of `chiralDiracOp` in the chiral angle `α`. -/
theorem chiralDiracOp_add_two_pi (d : DiracMatrices) (m α : ℝ) (ψ : SpinorField)
    (x : Fin 4 → ℝ) :
    chiralDiracOp d m (α + 2 * Real.pi) ψ x = chiralDiracOp d m α ψ x := by
  simp [chiralDiracOp_apply, chiralFactor_add_two_pi]

/-- A spinor field solves the free Dirac equation `(i γ^μ ∂_μ - m) ψ = 0`. -/
def SolvesDirac (d : DiracMatrices) (m : ℝ) (ψ : SpinorField) : Prop :=
  Differentiable ℝ ψ ∧ ∀ x, diracOp d m ψ x = 0

/-- Unapplied defining equation for `SolvesDirac`. -/
theorem solvesDirac_def :
    SolvesDirac = fun d m ψ ↦ Differentiable ℝ ψ ∧ ∀ x, diracOp d m ψ x = 0 := by rfl

/-- Characterization of `SolvesDirac`. -/
theorem solvesDirac_iff (d : DiracMatrices) (m : ℝ) (ψ : SpinorField) :
    SolvesDirac d m ψ ↔ Differentiable ℝ ψ ∧ ∀ x, diracOp d m ψ x = 0 := Iff.rfl

/-- A spinor field solves the Chiral Dirac Equation `(i γ^μ ∂_μ - m exp (-i α γ⁵)) ψ = 0`. -/
def SolvesCDE (d : DiracMatrices) (m α : ℝ) (ψ : SpinorField) : Prop :=
  Differentiable ℝ ψ ∧ ∀ x, chiralDiracOp d m α ψ x = 0

/-- Unapplied defining equation for `SolvesCDE`. -/
theorem solvesCDE_def :
    SolvesCDE = fun d m α ψ ↦ Differentiable ℝ ψ ∧ ∀ x, chiralDiracOp d m α ψ x = 0 := by rfl

/-- Characterization of `SolvesCDE`. -/
theorem solvesCDE_iff (d : DiracMatrices) (m α : ℝ) (ψ : SpinorField) :
    SolvesCDE d m α ψ ↔ Differentiable ℝ ψ ∧ ∀ x, chiralDiracOp d m α ψ x = 0 := Iff.rfl

/-- At chiral angle `α = 0`, solving the CDE is equivalent to solving the Dirac equation. -/
@[simp]
theorem solvesCDE_zero_iff (d : DiracMatrices) (m : ℝ) (ψ : SpinorField) :
    SolvesCDE d m 0 ψ ↔ SolvesDirac d m ψ := by
  simp [solvesCDE_iff, solvesDirac_iff]

/-- `2π`-periodicity of `SolvesCDE` in the chiral angle `α`. -/
theorem solvesCDE_add_two_pi_iff (d : DiracMatrices) (m α : ℝ) (ψ : SpinorField) :
    SolvesCDE d m (α + 2 * Real.pi) ψ ↔ SolvesCDE d m α ψ := by
  simp only [solvesCDE_iff, chiralDiracOp_add_two_pi]

/-! ## Unitary equivalence under chiral rotation -/

/-- Left cancellation `U(α) (U(-α) v) = v` on 4-spinors. -/
theorem chiralRotation_mulVec_neg_cancel (d : DiracMatrices) (α : ℝ) (v : Fin 4 → ℂ) :
    chiralRotation d α *ᵥ (chiralRotation d (-α) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, chiralRotation_mul_neg, Matrix.one_mulVec]

/-- Left cancellation `U(-α) (U(α) v) = v` on 4-spinors. -/
theorem chiralRotation_neg_mulVec_cancel (d : DiracMatrices) (α : ℝ) (v : Fin 4 → ℂ) :
    chiralRotation d (-α) *ᵥ (chiralRotation d α *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, chiralRotation_neg_mul, Matrix.one_mulVec]

/-- Injectivity of `U(α) *ᵥ ·` at zero. -/
@[simp]
theorem chiralRotation_mulVec_eq_zero_iff (d : DiracMatrices) (α : ℝ) (v : Fin 4 → ℂ) :
    chiralRotation d α *ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    calc
      v = chiralRotation d (-α) *ᵥ (chiralRotation d α *ᵥ v) :=
        (chiralRotation_neg_mulVec_cancel d α v).symm
      _ = chiralRotation d (-α) *ᵥ 0 := by rw [h]
      _ = 0 := Matrix.mulVec_zero _
  · intro h
    rw [h, Matrix.mulVec_zero]

/-- Pointwise intertwining of `chiralDiracOp` and `diracOp` by `chiralRotation`:
`(i γ^μ ∂_μ - m exp (-i α γ⁵)) (U(α) ψ) = U(-α) (i γ^μ ∂_μ - m) ψ`. -/
theorem chiralDiracOp_chiralRotation (d : DiracMatrices) (m α : ℝ) {ψ : SpinorField}
    {x : Fin 4 → ℝ} (hψ : DifferentiableAt ℝ ψ x) :
    chiralDiracOp d m α (fun y ↦ chiralRotation d α *ᵥ ψ y) x =
      chiralRotation d (-α) *ᵥ diracOp d m ψ x := by
  rw [chiralDiracOp_apply, diracOp_apply]
  have hderiv :
      (∑ μ : Fin 4,
        d.γ μ *ᵥ partialDeriv μ (fun y ↦ chiralRotation d α *ᵥ ψ y) x) =
      chiralRotation d (-α) *ᵥ (∑ μ : Fin 4, d.γ μ *ᵥ partialDeriv μ ψ x) := by
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [partialDeriv_mulVec_const (chiralRotation d α) hψ μ, Matrix.mulVec_mulVec,
      γ_mul_chiralRotation, ← Matrix.mulVec_mulVec]
  have hmass :
      chiralFactor d α *ᵥ (chiralRotation d α *ᵥ ψ x) = chiralRotation d (-α) *ᵥ ψ x := by
    rw [Matrix.mulVec_mulVec, chiralFactor_mul_chiralRotation]
  rw [hderiv, hmass, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]

/-- A spinor field `U(α) ψ` solves the CDE if and only if `ψ` solves the Dirac equation. -/
theorem solvesCDE_chiralRotation_iff (d : DiracMatrices) (m α : ℝ) (ψ : SpinorField) :
    SolvesCDE d m α (fun x ↦ chiralRotation d α *ᵥ ψ x) ↔ SolvesDirac d m ψ := by
  rw [solvesCDE_iff, solvesDirac_iff, differentiable_chiralRotation_mulVec_iff]
  constructor
  · rintro ⟨hψ, hcde⟩
    refine ⟨hψ, fun x ↦ ?_⟩
    have hx := hcde x
    rw [chiralDiracOp_chiralRotation d m α (hψ x), chiralRotation_mulVec_eq_zero_iff] at hx
    exact hx
  · rintro ⟨hψ, hde⟩
    refine ⟨hψ, fun x ↦ ?_⟩
    rw [chiralDiracOp_chiralRotation d m α (hψ x), hde x, Matrix.mulVec_zero]

/-- A spinor field `U(-α) ψ` solves the Dirac equation if and only if `ψ` solves the CDE. -/
theorem solvesDirac_chiralRotation_neg_iff (d : DiracMatrices) (m α : ℝ) (ψ : SpinorField) :
    SolvesDirac d m (fun x ↦ chiralRotation d (-α) *ᵥ ψ x) ↔ SolvesCDE d m α ψ := by
  have h := solvesCDE_chiralRotation_iff d m α (fun x ↦ chiralRotation d (-α) *ᵥ ψ x)
  have hid : (fun x ↦ chiralRotation d α *ᵥ (chiralRotation d (-α) *ᵥ ψ x)) = ψ := by
    ext x i
    rw [chiralRotation_mulVec_neg_cancel]
  rw [hid] at h
  exact h.symm

/-! ## Feynman slash and plane-wave solutions -/

/-- The Feynman slash matrix `p̸ = ∑_μ (η_{μμ} p^μ) γ^μ`. -/
def slash (d : DiracMatrices) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ μ : Fin 4, ((minkowskiDiag μ * p μ : ℝ) : ℂ) • d.γ μ

/-- Unapplied defining equation for `slash`. -/
theorem slash_def :
    slash = fun d p ↦ ∑ μ : Fin 4, ((minkowskiDiag μ * p μ : ℝ) : ℂ) • d.γ μ := by rfl

/-- Evaluation of `slash`. -/
@[simp]
theorem slash_apply (d : DiracMatrices) (p : Fin 4 → ℝ) :
    slash d p = ∑ μ : Fin 4, ((minkowskiDiag μ * p μ : ℝ) : ℂ) • d.γ μ := by rfl

/-- In the rest frame `p = (m, 0, 0, 0)`, the Feynman slash reduces to `m γ⁰`. -/
theorem slash_rest (d : DiracMatrices) (m : ℝ) :
    slash d ![m, 0, 0, 0] = (m : ℂ) • d.γ 0 := by
  rw [slash_apply, Fin.sum_univ_four]
  simp [minkowskiDiag_apply]

/-- `slash d p` anticommutes with `γ5 d`. -/
theorem slash_mul_γ5 (d : DiracMatrices) (p : Fin 4 → ℝ) :
    slash d p * γ5 d = -(γ5 d * slash d p) := by
  rw [slash_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, γ_mul_γ5, smul_neg]

/-- Positive-energy plane-wave factor `exp (-i p ⋅ x)`. -/
noncomputable def planeWavePlus (p x : Fin 4 → ℝ) : ℂ :=
  Complex.exp (-Complex.I * (minkowskiInner p x : ℂ))

/-- Unapplied defining equation for `planeWavePlus`. -/
theorem planeWavePlus_def :
    planeWavePlus = fun p x ↦ Complex.exp (-Complex.I * (minkowskiInner p x : ℂ)) := by rfl

/-- Evaluation of `planeWavePlus`. -/
theorem planeWavePlus_apply (p x : Fin 4 → ℝ) :
    planeWavePlus p x = Complex.exp (-Complex.I * (minkowskiInner p x : ℂ)) := by rfl

/-- `planeWavePlus p x` is everywhere nonzero. -/
@[simp]
theorem planeWavePlus_ne_zero (p x : Fin 4 → ℝ) : planeWavePlus p x ≠ 0 := by
  rw [planeWavePlus_apply]
  exact Complex.exp_ne_zero _

/-- Rest-frame evaluation `planeWavePlus ![m, 0, 0, 0] x = exp (-i m x₀)`. -/
theorem planeWavePlus_rest (m : ℝ) (x : Fin 4 → ℝ) :
    planeWavePlus ![m, 0, 0, 0] x = Complex.exp (-Complex.I * ((m * x 0 : ℝ) : ℂ)) := by
  rw [planeWavePlus_apply, minkowskiInner_rest]

/-- Negative-energy plane-wave factor `exp (+i p ⋅ x)`. -/
noncomputable def planeWaveMinus (p x : Fin 4 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (minkowskiInner p x : ℂ))

/-- Unapplied defining equation for `planeWaveMinus`. -/
theorem planeWaveMinus_def :
    planeWaveMinus = fun p x ↦ Complex.exp (Complex.I * (minkowskiInner p x : ℂ)) := by rfl

/-- Evaluation of `planeWaveMinus`. -/
theorem planeWaveMinus_apply (p x : Fin 4 → ℝ) :
    planeWaveMinus p x = Complex.exp (Complex.I * (minkowskiInner p x : ℂ)) := by rfl

/-- `planeWaveMinus p x` is everywhere nonzero. -/
@[simp]
theorem planeWaveMinus_ne_zero (p x : Fin 4 → ℝ) : planeWaveMinus p x ≠ 0 := by
  rw [planeWaveMinus_apply]
  exact Complex.exp_ne_zero _

/-- Rest-frame evaluation `planeWaveMinus ![m, 0, 0, 0] x = exp (+i m x₀)`. -/
theorem planeWaveMinus_rest (m : ℝ) (x : Fin 4 → ℝ) :
    planeWaveMinus ![m, 0, 0, 0] x = Complex.exp (Complex.I * ((m * x 0 : ℝ) : ℂ)) := by
  rw [planeWaveMinus_apply, minkowskiInner_rest]

/-- Differentiability of a constant spinor multiplied by `planeWavePlus`. -/
theorem differentiable_planeWavePlus_smul (p : Fin 4 → ℝ) (w : Fin 4 → ℂ) :
    Differentiable ℝ (fun x ↦ planeWavePlus p x • w) := by
  simpa only [planeWavePlus_def] using differentiable_smul_planeWave (-Complex.I) p w

/-- Differentiability of a constant spinor multiplied by `planeWaveMinus`. -/
theorem differentiable_planeWaveMinus_smul (p : Fin 4 → ℝ) (w : Fin 4 → ℂ) :
    Differentiable ℝ (fun x ↦ planeWaveMinus p x • w) := by
  simpa only [planeWaveMinus_def] using differentiable_smul_planeWave Complex.I p w

/-- Partial derivative of `planeWavePlus p y • w`. -/
theorem partialDeriv_smul_planeWavePlus (p : Fin 4 → ℝ) (w : Fin 4 → ℂ) (μ : Fin 4)
    (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ planeWavePlus p y • w) x =
      (-Complex.I * ((minkowskiDiag μ * p μ : ℝ) : ℂ) * planeWavePlus p x) • w := by
  simpa only [planeWavePlus_def] using partialDeriv_smul_planeWave (-Complex.I) p w μ x

/-- Partial derivative of `planeWaveMinus p y • w`. -/
theorem partialDeriv_smul_planeWaveMinus (p : Fin 4 → ℝ) (w : Fin 4 → ℂ) (μ : Fin 4)
    (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ planeWaveMinus p y • w) x =
      (Complex.I * ((minkowskiDiag μ * p μ : ℝ) : ℂ) * planeWaveMinus p x) • w := by
  simpa only [planeWaveMinus_def] using partialDeriv_smul_planeWave Complex.I p w μ x

private theorem sum_gamma_partialDeriv_planeWavePlus (d : DiracMatrices) (p : Fin 4 → ℝ)
    (w : Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    Complex.I • (∑ μ : Fin 4, d.γ μ *ᵥ partialDeriv μ (fun y ↦ planeWavePlus p y • w) x) =
      planeWavePlus p x • (slash d p *ᵥ w) := by
  have hterm :
      (∑ μ : Fin 4, d.γ μ *ᵥ partialDeriv μ (fun y ↦ planeWavePlus p y • w) x) =
        (-Complex.I * planeWavePlus p x) • (slash d p *ᵥ w) := by
    rw [slash_apply, Matrix.sum_mulVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [partialDeriv_smul_planeWavePlus, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul]
    congr 1
    ring
  rw [hterm, smul_smul]
  have hi : Complex.I * (-Complex.I * planeWavePlus p x) = planeWavePlus p x := by
    calc
      Complex.I * (-Complex.I * planeWavePlus p x)
          = -(Complex.I * Complex.I) * planeWavePlus p x := by ring
      _ = -(-1) * planeWavePlus p x := by rw [Complex.I_mul_I]
      _ = planeWavePlus p x := by ring
  rw [hi]

private theorem sum_gamma_partialDeriv_planeWaveMinus (d : DiracMatrices) (p : Fin 4 → ℝ)
    (w : Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    Complex.I • (∑ μ : Fin 4, d.γ μ *ᵥ partialDeriv μ (fun y ↦ planeWaveMinus p y • w) x) =
      -(planeWaveMinus p x • (slash d p *ᵥ w)) := by
  have hterm :
      (∑ μ : Fin 4, d.γ μ *ᵥ partialDeriv μ (fun y ↦ planeWaveMinus p y • w) x) =
        (Complex.I * planeWaveMinus p x) • (slash d p *ᵥ w) := by
    rw [slash_apply, Matrix.sum_mulVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [partialDeriv_smul_planeWaveMinus, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul]
    congr 1
    ring
  rw [hterm, smul_smul]
  have hi : Complex.I * (Complex.I * planeWaveMinus p x) = -planeWaveMinus p x := by
    calc
      Complex.I * (Complex.I * planeWaveMinus p x)
          = (Complex.I * Complex.I) * planeWaveMinus p x := by ring
      _ = (-1) * planeWaveMinus p x := by rw [Complex.I_mul_I]
      _ = -planeWaveMinus p x := by ring
  rw [hi, neg_smul]

/-- Action of `diracOp` on a positive-energy plane wave `planeWavePlus p x • w`. -/
theorem diracOp_planeWavePlus (d : DiracMatrices) (m : ℝ) (p : Fin 4 → ℝ) (w : Fin 4 → ℂ)
    (x : Fin 4 → ℝ) :
    diracOp d m (fun y ↦ planeWavePlus p y • w) x =
      planeWavePlus p x • (slash d p *ᵥ w - (m : ℂ) • w) := by
  rw [diracOp_apply, sum_gamma_partialDeriv_planeWavePlus, smul_sub, smul_comm (m : ℂ)]

/-- Action of `diracOp` on a negative-energy plane wave `planeWaveMinus p x • w`. -/
theorem diracOp_planeWaveMinus (d : DiracMatrices) (m : ℝ) (p : Fin 4 → ℝ) (w : Fin 4 → ℂ)
    (x : Fin 4 → ℝ) :
    diracOp d m (fun y ↦ planeWaveMinus p y • w) x =
      -(planeWaveMinus p x • (slash d p *ᵥ w + (m : ℂ) • w)) := by
  rw [diracOp_apply, sum_gamma_partialDeriv_planeWaveMinus, smul_add, smul_comm (m : ℂ),
    neg_add, sub_eq_add_neg]

/-- Action of `chiralDiracOp` on a positive-energy plane wave `planeWavePlus p x • w`. -/
theorem chiralDiracOp_planeWavePlus (d : DiracMatrices) (m α : ℝ) (p : Fin 4 → ℝ)
    (w : Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    chiralDiracOp d m α (fun y ↦ planeWavePlus p y • w) x =
      planeWavePlus p x • (slash d p *ᵥ w - (m : ℂ) • (chiralFactor d α *ᵥ w)) := by
  rw [chiralDiracOp_apply, sum_gamma_partialDeriv_planeWavePlus, Matrix.mulVec_smul,
    smul_sub, smul_comm (m : ℂ)]

/-- Action of `chiralDiracOp` on a negative-energy plane wave `planeWaveMinus p x • w`. -/
theorem chiralDiracOp_planeWaveMinus (d : DiracMatrices) (m α : ℝ) (p : Fin 4 → ℝ)
    (w : Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    chiralDiracOp d m α (fun y ↦ planeWaveMinus p y • w) x =
      -(planeWaveMinus p x • (slash d p *ᵥ w + (m : ℂ) • (chiralFactor d α *ᵥ w))) := by
  rw [chiralDiracOp_apply, sum_gamma_partialDeriv_planeWaveMinus, Matrix.mulVec_smul,
    smul_add, smul_comm (m : ℂ), neg_add, sub_eq_add_neg]

/-- A positive-energy plane wave `w e^{-i p ⋅ x}` solves the Dirac equation iff `p̸ w = m w`. -/
theorem solvesDirac_planeWavePlus_iff (d : DiracMatrices) (m : ℝ) (p : Fin 4 → ℝ)
    (w : Fin 4 → ℂ) :
    SolvesDirac d m (fun x ↦ planeWavePlus p x • w) ↔ slash d p *ᵥ w = (m : ℂ) • w := by
  rw [solvesDirac_iff]
  constructor
  · rintro ⟨_, hde⟩
    have h0 := hde 0
    rw [diracOp_planeWavePlus, smul_eq_zero] at h0
    rcases h0 with hzero | hsub
    · exact False.elim (planeWavePlus_ne_zero p 0 hzero)
    · exact sub_eq_zero.mp hsub
  · intro hw
    refine ⟨differentiable_planeWavePlus_smul p w, fun x ↦ ?_⟩
    rw [diracOp_planeWavePlus, hw, sub_self, smul_zero]

/-- A negative-energy plane wave `w e^{+i p ⋅ x}` solves the Dirac equation iff `p̸ w = -m w`. -/
theorem solvesDirac_planeWaveMinus_iff (d : DiracMatrices) (m : ℝ) (p : Fin 4 → ℝ)
    (w : Fin 4 → ℂ) :
    SolvesDirac d m (fun x ↦ planeWaveMinus p x • w) ↔ slash d p *ᵥ w = -(m : ℂ) • w := by
  rw [solvesDirac_iff]
  constructor
  · rintro ⟨_, hde⟩
    have h0 := hde 0
    rw [diracOp_planeWaveMinus, neg_eq_zero, smul_eq_zero] at h0
    rcases h0 with hzero | hadd
    · exact False.elim (planeWaveMinus_ne_zero p 0 hzero)
    · rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hadd
  · intro hw
    refine ⟨differentiable_planeWaveMinus_smul p w, fun x ↦ ?_⟩
    rw [diracOp_planeWaveMinus, hw, neg_smul, neg_add_cancel, smul_zero, neg_zero]

/-- A positive-energy plane wave `w e^{-i p ⋅ x}` solves the CDE iff `p̸ w = m e^{-i α γ⁵} w`. -/
theorem solvesCDE_planeWavePlus_iff (d : DiracMatrices) (m α : ℝ) (p : Fin 4 → ℝ)
    (w : Fin 4 → ℂ) :
    SolvesCDE d m α (fun x ↦ planeWavePlus p x • w) ↔
      slash d p *ᵥ w = (m : ℂ) • (chiralFactor d α *ᵥ w) := by
  rw [solvesCDE_iff]
  constructor
  · rintro ⟨_, hcde⟩
    have h0 := hcde 0
    rw [chiralDiracOp_planeWavePlus, smul_eq_zero] at h0
    rcases h0 with hzero | hsub
    · exact False.elim (planeWavePlus_ne_zero p 0 hzero)
    · exact sub_eq_zero.mp hsub
  · intro hw
    refine ⟨differentiable_planeWavePlus_smul p w, fun x ↦ ?_⟩
    rw [chiralDiracOp_planeWavePlus, hw, sub_self, smul_zero]

/-- A negative-energy plane wave `w e^{+i p ⋅ x}` solves the CDE iff `p̸ w = -m e^{-i α γ⁵} w`. -/
theorem solvesCDE_planeWaveMinus_iff (d : DiracMatrices) (m α : ℝ) (p : Fin 4 → ℝ)
    (w : Fin 4 → ℂ) :
    SolvesCDE d m α (fun x ↦ planeWaveMinus p x • w) ↔
      slash d p *ᵥ w = -(m : ℂ) • (chiralFactor d α *ᵥ w) := by
  rw [solvesCDE_iff]
  constructor
  · rintro ⟨_, hcde⟩
    have h0 := hcde 0
    rw [chiralDiracOp_planeWaveMinus, neg_eq_zero, smul_eq_zero] at h0
    rcases h0 with hzero | hadd
    · exact False.elim (planeWaveMinus_ne_zero p 0 hzero)
    · rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hadd
  · intro hw
    refine ⟨differentiable_planeWaveMinus_smul p w, fun x ↦ ?_⟩
    rw [chiralDiracOp_planeWaveMinus, hw, neg_smul, neg_add_cancel, smul_zero, neg_zero]

/-! ## Explicit Dirac and chiral plane-wave spinors -/

/-- Relativistic on-shell energy `E(p) = √(m² + |p|²)`. -/
noncomputable def onShellEnergy (m : ℝ) (pVec : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + ∑ i : Fin 3, pVec i ^ 2)

/-- Unapplied defining equation for `onShellEnergy`. -/
theorem onShellEnergy_def :
    onShellEnergy = fun m pVec ↦ Real.sqrt (m ^ 2 + ∑ i : Fin 3, pVec i ^ 2) := by rfl

/-- Evaluation of `onShellEnergy`. -/
theorem onShellEnergy_apply (m : ℝ) (pVec : Fin 3 → ℝ) :
    onShellEnergy m pVec = Real.sqrt (m ^ 2 + ∑ i : Fin 3, pVec i ^ 2) := by rfl

/-- Nonnegativity of `onShellEnergy`. -/
theorem onShellEnergy_nonneg (m : ℝ) (pVec : Fin 3 → ℝ) : 0 ≤ onShellEnergy m pVec :=
  Real.sqrt_nonneg _

/-- Squared on-shell energy `E(p)² = m² + |p|²`. -/
theorem onShellEnergy_sq (m : ℝ) (pVec : Fin 3 → ℝ) :
    onShellEnergy m pVec ^ 2 = m ^ 2 + ∑ i : Fin 3, pVec i ^ 2 := by
  rw [onShellEnergy_apply]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg m) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (pVec i)))

/-- At zero spatial momentum for `0 < m`, `onShellEnergy m 0 = m`. -/
theorem onShellEnergy_zero_of_pos {m : ℝ} (hm : 0 < m) : onShellEnergy m 0 = m := by
  rw [onShellEnergy_apply]
  simp [Real.sqrt_sq hm.le]

/-- For `0 < m`, `0 < E(p) + m`. -/
theorem onShellEnergy_add_mass_pos {m : ℝ} (pVec : Fin 3 → ℝ) (hm : 0 < m) :
    0 < onShellEnergy m pVec + m :=
  add_pos_of_nonneg_of_pos (onShellEnergy_nonneg m pVec) hm

/-- On-shell 4-momentum `(E(p), p₁, p₂, p₃)`. -/
noncomputable def onShellMomentum (m : ℝ) (pVec : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons (onShellEnergy m pVec) pVec

/-- Unapplied defining equation for `onShellMomentum`. -/
theorem onShellMomentum_def :
    onShellMomentum = fun m pVec ↦ Fin.cons (onShellEnergy m pVec) pVec := by rfl

/-- Evaluation of `onShellMomentum`. -/
theorem onShellMomentum_apply (m : ℝ) (pVec : Fin 3 → ℝ) :
    onShellMomentum m pVec = Fin.cons (onShellEnergy m pVec) pVec := by rfl

/-- Temporal component of `onShellMomentum`. -/
@[simp]
theorem onShellMomentum_zero (m : ℝ) (pVec : Fin 3 → ℝ) :
    onShellMomentum m pVec 0 = onShellEnergy m pVec := by
  rw [onShellMomentum_apply, Fin.cons_zero]

/-- Spatial components of `onShellMomentum`. -/
@[simp]
theorem onShellMomentum_succ (m : ℝ) (pVec : Fin 3 → ℝ) (i : Fin 3) :
    onShellMomentum m pVec i.succ = pVec i := by
  rw [onShellMomentum_apply, Fin.cons_succ]

/-- At zero spatial momentum for `0 < m`, `onShellMomentum m 0 = ![m, 0, 0, 0]`. -/
theorem onShellMomentum_zero_of_pos {m : ℝ} (hm : 0 < m) :
    onShellMomentum m 0 = ![m, 0, 0, 0] := by
  ext μ
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp [onShellEnergy_zero_of_pos hm]
  · rw [onShellMomentum_succ]
    fin_cases i <;> rfl

/-- On-shell relation `p ⋅ p = m²`. -/
theorem minkowskiInner_self_onShellMomentum (m : ℝ) (pVec : Fin 3 → ℝ) :
    minkowskiInner (onShellMomentum m pVec) (onShellMomentum m pVec) = m ^ 2 := by
  rw [minkowskiInner_eq_sub, onShellMomentum_zero]
  simp only [onShellMomentum_succ, ← sq, onShellEnergy_sq]
  ring

/-- Positive-energy Dirac particle spinor `u_s(p; 0)` in the standard Dirac representation. -/
noncomputable def diracSpinorU (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) : Fin 4 → ℂ :=
  let q : ℂ := ((onShellEnergy m pVec + m : ℝ) : ℂ)
  let n : ℂ := (Real.sqrt ((onShellEnergy m pVec + m) / (2 * m)) : ℂ)
  if s = 0 then
    n • ![1, 0, (pVec 2 : ℂ) / q, ((pVec 0 : ℂ) + Complex.I * (pVec 1 : ℂ)) / q]
  else
    n • ![0, 1, ((pVec 0 : ℂ) - Complex.I * (pVec 1 : ℂ)) / q, -(pVec 2 : ℂ) / q]

/-- Unapplied defining equation for `diracSpinorU`. -/
theorem diracSpinorU_def :
    diracSpinorU = fun m pVec s ↦
      let q : ℂ := ((onShellEnergy m pVec + m : ℝ) : ℂ)
      let n : ℂ := (Real.sqrt ((onShellEnergy m pVec + m) / (2 * m)) : ℂ)
      if s = 0 then
        n • ![1, 0, (pVec 2 : ℂ) / q, ((pVec 0 : ℂ) + Complex.I * (pVec 1 : ℂ)) / q]
      else
        n • ![0, 1, ((pVec 0 : ℂ) - Complex.I * (pVec 1 : ℂ)) / q, -(pVec 2 : ℂ) / q] := by
  rfl

/-- Evaluation of `diracSpinorU`. -/
theorem diracSpinorU_apply (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) :
    diracSpinorU m pVec s =
      let q : ℂ := ((onShellEnergy m pVec + m : ℝ) : ℂ)
      let n : ℂ := (Real.sqrt ((onShellEnergy m pVec + m) / (2 * m)) : ℂ)
      if s = 0 then
        n • ![1, 0, (pVec 2 : ℂ) / q, ((pVec 0 : ℂ) + Complex.I * (pVec 1 : ℂ)) / q]
      else
        n • ![0, 1, ((pVec 0 : ℂ) - Complex.I * (pVec 1 : ℂ)) / q, -(pVec 2 : ℂ) / q] := by
  rfl

/-- Coordinate formula for `diracSpinorU` with spin index `0`. -/
theorem diracSpinorU_zero (m : ℝ) (pVec : Fin 3 → ℝ) :
    diracSpinorU m pVec 0 =
      (Real.sqrt ((onShellEnergy m pVec + m) / (2 * m)) : ℂ) •
        ![1, 0, (pVec 2 : ℂ) / ((onShellEnergy m pVec + m : ℝ) : ℂ),
          ((pVec 0 : ℂ) + Complex.I * (pVec 1 : ℂ)) /
            ((onShellEnergy m pVec + m : ℝ) : ℂ)] := by
  simp [diracSpinorU_apply]

/-- Coordinate formula for `diracSpinorU` with spin index `1`. -/
theorem diracSpinorU_one (m : ℝ) (pVec : Fin 3 → ℝ) :
    diracSpinorU m pVec 1 =
      (Real.sqrt ((onShellEnergy m pVec + m) / (2 * m)) : ℂ) •
        ![0, 1,
          ((pVec 0 : ℂ) - Complex.I * (pVec 1 : ℂ)) /
            ((onShellEnergy m pVec + m : ℝ) : ℂ),
          -(pVec 2 : ℂ) / ((onShellEnergy m pVec + m : ℝ) : ℂ)] := by
  simp [diracSpinorU_apply]

/-- Negative-energy Dirac antiparticle spinor `v_s(p; 0)` in the standard representation. -/
noncomputable def diracSpinorV (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) : Fin 4 → ℂ :=
  let q : ℂ := ((onShellEnergy m pVec + m : ℝ) : ℂ)
  let n : ℂ := (Real.sqrt ((onShellEnergy m pVec + m) / (2 * m)) : ℂ)
  if s = 0 then
    n • ![((pVec 0 : ℂ) - Complex.I * (pVec 1 : ℂ)) / q, -(pVec 2 : ℂ) / q, 0, 1]
  else
    n • ![(pVec 2 : ℂ) / q, ((pVec 0 : ℂ) + Complex.I * (pVec 1 : ℂ)) / q, 1, 0]

/-- Unapplied defining equation for `diracSpinorV`. -/
theorem diracSpinorV_def :
    diracSpinorV = fun m pVec s ↦
      let q : ℂ := ((onShellEnergy m pVec + m : ℝ) : ℂ)
      let n : ℂ := (Real.sqrt ((onShellEnergy m pVec + m) / (2 * m)) : ℂ)
      if s = 0 then
        n • ![((pVec 0 : ℂ) - Complex.I * (pVec 1 : ℂ)) / q, -(pVec 2 : ℂ) / q, 0, 1]
      else
        n • ![(pVec 2 : ℂ) / q, ((pVec 0 : ℂ) + Complex.I * (pVec 1 : ℂ)) / q, 1, 0] := by
  rfl

/-- Evaluation of `diracSpinorV`. -/
theorem diracSpinorV_apply (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) :
    diracSpinorV m pVec s =
      let q : ℂ := ((onShellEnergy m pVec + m : ℝ) : ℂ)
      let n : ℂ := (Real.sqrt ((onShellEnergy m pVec + m) / (2 * m)) : ℂ)
      if s = 0 then
        n • ![((pVec 0 : ℂ) - Complex.I * (pVec 1 : ℂ)) / q, -(pVec 2 : ℂ) / q, 0, 1]
      else
        n • ![(pVec 2 : ℂ) / q, ((pVec 0 : ℂ) + Complex.I * (pVec 1 : ℂ)) / q, 1, 0] := by
  rfl

/-- Coordinate formula for `diracSpinorV` with spin index `0`. -/
theorem diracSpinorV_zero (m : ℝ) (pVec : Fin 3 → ℝ) :
    diracSpinorV m pVec 0 =
      (Real.sqrt ((onShellEnergy m pVec + m) / (2 * m)) : ℂ) •
        ![((pVec 0 : ℂ) - Complex.I * (pVec 1 : ℂ)) /
            ((onShellEnergy m pVec + m : ℝ) : ℂ),
          -(pVec 2 : ℂ) / ((onShellEnergy m pVec + m : ℝ) : ℂ), 0, 1] := by
  simp [diracSpinorV_apply]

/-- Coordinate formula for `diracSpinorV` with spin index `1`. -/
theorem diracSpinorV_one (m : ℝ) (pVec : Fin 3 → ℝ) :
    diracSpinorV m pVec 1 =
      (Real.sqrt ((onShellEnergy m pVec + m) / (2 * m)) : ℂ) •
        ![(pVec 2 : ℂ) / ((onShellEnergy m pVec + m : ℝ) : ℂ),
          ((pVec 0 : ℂ) + Complex.I * (pVec 1 : ℂ)) /
            ((onShellEnergy m pVec + m : ℝ) : ℂ), 1, 0] := by
  simp [diracSpinorV_apply]

private theorem spinorNorm_rest_of_pos {m : ℝ} (hm : 0 < m) :
    Real.sqrt ((onShellEnergy m 0 + m) / (2 * m)) = 1 := by
  rw [onShellEnergy_zero_of_pos hm]
  have hdiv : (m + m) / (2 * m) = 1 := by
    have hm0 : m ≠ 0 := hm.ne'
    field_simp
    ring
  rw [hdiv, Real.sqrt_one]

private theorem spinorNorm_ne_zero {m : ℝ} (pVec : Fin 3 → ℝ) (hm : 0 < m) :
    (Real.sqrt ((onShellEnergy m pVec + m) / (2 * m)) : ℂ) ≠ 0 := by
  have hnum : 0 < onShellEnergy m pVec + m := onShellEnergy_add_mass_pos pVec hm
  have hden : 0 < 2 * m := by linarith
  have hsqrt : 0 < Real.sqrt ((onShellEnergy m pVec + m) / (2 * m)) :=
    Real.sqrt_pos.mpr (div_pos hnum hden)
  exact Complex.ofReal_ne_zero.mpr hsqrt.ne'

/-- Rest-frame form of `diracSpinorU` for `0 < m`. -/
theorem diracSpinorU_rest {m : ℝ} (hm : 0 < m) (s : Fin 2) :
    diracSpinorU m 0 s = if s = 0 then ![1, 0, 0, 0] else ![0, 1, 0, 0] := by
  fin_cases s
  · simp [diracSpinorU_zero, spinorNorm_rest_of_pos hm]
  · simp [diracSpinorU_one, spinorNorm_rest_of_pos hm]

/-- Rest-frame form of `diracSpinorV` for `0 < m`. -/
theorem diracSpinorV_rest {m : ℝ} (hm : 0 < m) (s : Fin 2) :
    diracSpinorV m 0 s = if s = 0 then ![0, 0, 0, 1] else ![0, 0, 1, 0] := by
  fin_cases s
  · simp [diracSpinorV_zero, spinorNorm_rest_of_pos hm]
  · simp [diracSpinorV_one, spinorNorm_rest_of_pos hm]

/-- Non-vanishing of `diracSpinorU m pVec s` for `0 < m`. -/
theorem diracSpinorU_ne_zero {m : ℝ} (pVec : Fin 3 → ℝ) (s : Fin 2) (hm : 0 < m) :
    diracSpinorU m pVec s ≠ 0 := by
  have hn := spinorNorm_ne_zero pVec hm
  fin_cases s
  · intro h
    have h0 := congrFun h 0
    simp [diracSpinorU_zero, hn] at h0
  · intro h
    have h1 := congrFun h 1
    simp [diracSpinorU_one, hn] at h1

/-- Non-vanishing of `diracSpinorV m pVec s` for `0 < m`. -/
theorem diracSpinorV_ne_zero {m : ℝ} (pVec : Fin 3 → ℝ) (s : Fin 2) (hm : 0 < m) :
    diracSpinorV m pVec s ≠ 0 := by
  have hn := spinorNorm_ne_zero pVec hm
  fin_cases s
  · intro h
    have h3 := congrFun h 3
    simp [diracSpinorV_zero, hn] at h3
  · intro h
    have h2 := congrFun h 2
    simp [diracSpinorV_one, hn] at h2

/-- Action of `γ⁵` on `diracSpinorU`: `γ⁵ u_s(p; 0) = v_{1-s}(p; 0)`. -/
theorem γ5_mulVec_diracSpinorU (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) :
    γ5 diracGamma *ᵥ diracSpinorU m pVec s = diracSpinorV m pVec (1 - s) := by
  fin_cases s
  · change γ5 diracGamma *ᵥ diracSpinorU m pVec 0 = diracSpinorV m pVec (1 - 0)
    rw [diracSpinorU_zero, Matrix.mulVec_smul, diracGamma_γ5_mulVec]
    have h1 : (1 - (0 : Fin 2)) = 1 := rfl
    rw [h1, diracSpinorV_one]
    rfl
  · change γ5 diracGamma *ᵥ diracSpinorU m pVec 1 = diracSpinorV m pVec (1 - 1)
    rw [diracSpinorU_one, Matrix.mulVec_smul, diracGamma_γ5_mulVec]
    have h0 : (1 - (1 : Fin 2)) = 0 := rfl
    rw [h0, diracSpinorV_zero]
    rfl

/-- Action of `γ⁵` on `diracSpinorV`: `γ⁵ v_s(p; 0) = u_{1-s}(p; 0)`. -/
theorem γ5_mulVec_diracSpinorV (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) :
    γ5 diracGamma *ᵥ diracSpinorV m pVec s = diracSpinorU m pVec (1 - s) := by
  have hs : (1 - (1 - s)) = s := by fin_cases s <;> rfl
  calc
    γ5 diracGamma *ᵥ diracSpinorV m pVec s
        = γ5 diracGamma *ᵥ (γ5 diracGamma *ᵥ diracSpinorU m pVec (1 - s)) := by
          rw [γ5_mulVec_diracSpinorU, hs]
    _ = (γ5 diracGamma * γ5 diracGamma) *ᵥ diracSpinorU m pVec (1 - s) :=
          Matrix.mulVec_mulVec _ _ _
    _ = diracSpinorU m pVec (1 - s) := by rw [γ5_sq, Matrix.one_mulVec]

private theorem slash_diracGamma_onShell_mulVec (m : ℝ) (pVec : Fin 3 → ℝ) (v : Fin 4 → ℂ) :
    slash diracGamma (onShellMomentum m pVec) *ᵥ v =
      (onShellEnergy m pVec : ℂ) • ![v 0, v 1, -v 2, -v 3] -
        (pVec 0 : ℂ) • ![v 3, v 2, -v 1, -v 0] -
        (pVec 1 : ℂ) • ![-Complex.I * v 3, Complex.I * v 2, Complex.I * v 1, -Complex.I * v 0] -
        (pVec 2 : ℂ) • ![v 2, -v 3, -v 0, v 1] := by
  rw [slash_apply, Matrix.sum_mulVec, Fin.sum_univ_four]
  simp only [Matrix.smul_mulVec, diracGamma_zero_mulVec, diracGamma_one_mulVec,
    diracGamma_two_mulVec, diracGamma_three_mulVec]
  have h0 : minkowskiDiag 0 * onShellMomentum m pVec 0 = onShellEnergy m pVec := by
    simp [minkowskiDiag_zero]
  have h1 : minkowskiDiag 1 * onShellMomentum m pVec 1 = -pVec 0 := by
    have hs : minkowskiDiag 1 = -1 := minkowskiDiag_one
    have hp : onShellMomentum m pVec 1 = pVec 0 := onShellMomentum_succ m pVec 0
    rw [hs, hp, neg_one_mul]
  have h2 : minkowskiDiag 2 * onShellMomentum m pVec 2 = -pVec 1 := by
    have hs : minkowskiDiag 2 = -1 := minkowskiDiag_two
    have hp : onShellMomentum m pVec 2 = pVec 1 := onShellMomentum_succ m pVec 1
    rw [hs, hp, neg_one_mul]
  have h3 : minkowskiDiag 3 * onShellMomentum m pVec 3 = -pVec 2 := by
    have hs : minkowskiDiag 3 = -1 := minkowskiDiag_three
    have hp : onShellMomentum m pVec 3 = pVec 2 := onShellMomentum_succ m pVec 2
    rw [hs, hp, neg_one_mul]
  rw [h0, h1, h2, h3]
  simp only [Complex.ofReal_neg, neg_smul]
  abel

/-- On-shell eigenvalue equation `p̸ u_s(p; 0) = m u_s(p; 0)` for `0 < m`. -/
theorem slash_mulVec_diracSpinorU (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) (hm : 0 < m) :
    slash diracGamma (onShellMomentum m pVec) *ᵥ diracSpinorU m pVec s =
      (m : ℂ) • diracSpinorU m pVec s := by
  have hq : (onShellEnergy m pVec : ℂ) + (m : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (onShellEnergy_add_mass_pos pVec hm).ne'
  have hE :
      (onShellEnergy m pVec : ℂ) ^ 2 =
        (m : ℂ) ^ 2 + (pVec 0 : ℂ) ^ 2 + (pVec 1 : ℂ) ^ 2 + (pVec 2 : ℂ) ^ 2 := by
    have hR := onShellEnergy_sq m pVec
    rw [Fin.sum_univ_three] at hR
    exact_mod_cast (by linarith : onShellEnergy m pVec ^ 2 =
      m ^ 2 + pVec 0 ^ 2 + pVec 1 ^ 2 + pVec 2 ^ 2)
  fin_cases s
  · change slash diracGamma (onShellMomentum m pVec) *ᵥ diracSpinorU m pVec 0 =
      (m : ℂ) • diracSpinorU m pVec 0
    rw [diracSpinorU_zero, Matrix.mulVec_smul, smul_comm (m : ℂ)]
    congr 1
    rw [slash_diracGamma_onShell_mulVec]
    ext i
    fin_cases i <;> simp
    · field_simp [hq]
      rw [← sub_eq_zero]
      ring_nf
      rw [hE, Complex.I_sq]
      ring
    · field_simp [hq]
      ring
    · field_simp [hq]
      ring
    · field_simp [hq]
      ring
  · change slash diracGamma (onShellMomentum m pVec) *ᵥ diracSpinorU m pVec 1 =
      (m : ℂ) • diracSpinorU m pVec 1
    rw [diracSpinorU_one, Matrix.mulVec_smul, smul_comm (m : ℂ)]
    congr 1
    rw [slash_diracGamma_onShell_mulVec]
    ext i
    fin_cases i <;> simp
    · field_simp [hq]
      ring
    · field_simp [hq]
      rw [← sub_eq_zero]
      ring_nf
      rw [hE, Complex.I_sq]
      ring
    · field_simp [hq]
      ring
    · field_simp [hq]
      ring

/-- On-shell eigenvalue equation `p̸ v_s(p; 0) = -m v_s(p; 0)` for `0 < m`. -/
theorem slash_mulVec_diracSpinorV (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) (hm : 0 < m) :
    slash diracGamma (onShellMomentum m pVec) *ᵥ diracSpinorV m pVec s =
      -(m : ℂ) • diracSpinorV m pVec s := by
  have hs : (1 - (1 - s)) = s := by fin_cases s <;> rfl
  calc
    slash diracGamma (onShellMomentum m pVec) *ᵥ diracSpinorV m pVec s
        = slash diracGamma (onShellMomentum m pVec) *ᵥ
            (γ5 diracGamma *ᵥ diracSpinorU m pVec (1 - s)) := by
          rw [γ5_mulVec_diracSpinorU, hs]
    _ = (slash diracGamma (onShellMomentum m pVec) * γ5 diracGamma) *ᵥ
          diracSpinorU m pVec (1 - s) := Matrix.mulVec_mulVec _ _ _
    _ = -(γ5 diracGamma *ᵥ
          (slash diracGamma (onShellMomentum m pVec) *ᵥ diracSpinorU m pVec (1 - s))) := by
          rw [slash_mul_γ5, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    _ = -(γ5 diracGamma *ᵥ ((m : ℂ) • diracSpinorU m pVec (1 - s))) := by
          rw [slash_mulVec_diracSpinorU m pVec (1 - s) hm]
    _ = -(m : ℂ) • (γ5 diracGamma *ᵥ diracSpinorU m pVec (1 - s)) := by
          rw [Matrix.mulVec_smul, neg_smul]
    _ = -(m : ℂ) • diracSpinorV m pVec s := by
          rw [γ5_mulVec_diracSpinorU, hs]

/-- Positive-energy plane-wave Dirac solution `ψ⁺(x; 0) = u_s(p; 0) e^{-i p ⋅ x}`. -/
noncomputable def psiPlus0 (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) : SpinorField :=
  fun x ↦ planeWavePlus (onShellMomentum m pVec) x • diracSpinorU m pVec s

/-- Unapplied defining equation for `psiPlus0`. -/
theorem psiPlus0_def :
    psiPlus0 = fun m pVec s x ↦
      planeWavePlus (onShellMomentum m pVec) x • diracSpinorU m pVec s := by rfl

/-- Evaluation of `psiPlus0`. -/
@[simp]
theorem psiPlus0_apply (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) (x : Fin 4 → ℝ) :
    psiPlus0 m pVec s x =
      planeWavePlus (onShellMomentum m pVec) x • diracSpinorU m pVec s := by rfl

/-- Negative-energy plane-wave Dirac solution `ψ⁻(x; 0) = v_s(p; 0) e^{+i p ⋅ x}`. -/
noncomputable def psiMinus0 (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) : SpinorField :=
  fun x ↦ planeWaveMinus (onShellMomentum m pVec) x • diracSpinorV m pVec s

/-- Unapplied defining equation for `psiMinus0`. -/
theorem psiMinus0_def :
    psiMinus0 = fun m pVec s x ↦
      planeWaveMinus (onShellMomentum m pVec) x • diracSpinorV m pVec s := by rfl

/-- Evaluation of `psiMinus0`. -/
@[simp]
theorem psiMinus0_apply (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) (x : Fin 4 → ℝ) :
    psiMinus0 m pVec s x =
      planeWaveMinus (onShellMomentum m pVec) x • diracSpinorV m pVec s := by rfl

/-- `psiPlus0` solves the free Dirac equation for `0 < m`. -/
theorem solvesDirac_psiPlus0 {m : ℝ} (pVec : Fin 3 → ℝ) (s : Fin 2) (hm : 0 < m) :
    SolvesDirac diracGamma m (psiPlus0 m pVec s) :=
  (solvesDirac_planeWavePlus_iff diracGamma m (onShellMomentum m pVec)
    (diracSpinorU m pVec s)).mpr (slash_mulVec_diracSpinorU m pVec s hm)

/-- `psiMinus0` solves the free Dirac equation for `0 < m`. -/
theorem solvesDirac_psiMinus0 {m : ℝ} (pVec : Fin 3 → ℝ) (s : Fin 2) (hm : 0 < m) :
    SolvesDirac diracGamma m (psiMinus0 m pVec s) :=
  (solvesDirac_planeWaveMinus_iff diracGamma m (onShellMomentum m pVec)
    (diracSpinorV m pVec s)).mpr (slash_mulVec_diracSpinorV m pVec s hm)

/-- Chiral-rotated positive-energy spinor
`u_s(p; α) = cos (α / 2) u_s(p; 0) + i sin (α / 2) v_{1-s}(p; 0)`. -/
noncomputable def chiralSpinorU (m : ℝ) (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) : Fin 4 → ℂ :=
  (Real.cos (α / 2) : ℂ) • diracSpinorU m pVec s +
    (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorV m pVec (1 - s)

/-- Unapplied defining equation for `chiralSpinorU`. -/
theorem chiralSpinorU_def :
    chiralSpinorU = fun m pVec α s ↦
      (Real.cos (α / 2) : ℂ) • diracSpinorU m pVec s +
        (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorV m pVec (1 - s) := by rfl

/-- Evaluation of `chiralSpinorU`. -/
theorem chiralSpinorU_apply (m : ℝ) (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) :
    chiralSpinorU m pVec α s =
      (Real.cos (α / 2) : ℂ) • diracSpinorU m pVec s +
        (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorV m pVec (1 - s) := by rfl

/-- At `α = 0`, `chiralSpinorU` reduces to `diracSpinorU`. -/
@[simp]
theorem chiralSpinorU_zero (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) :
    chiralSpinorU m pVec 0 s = diracSpinorU m pVec s := by
  simp [chiralSpinorU_apply]

/-- Chiral-rotated negative-energy spinor
`v_s(p; α) = cos (α / 2) v_s(p; 0) + i sin (α / 2) u_{1-s}(p; 0)`. -/
noncomputable def chiralSpinorV (m : ℝ) (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) : Fin 4 → ℂ :=
  (Real.cos (α / 2) : ℂ) • diracSpinorV m pVec s +
    (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorU m pVec (1 - s)

/-- Unapplied defining equation for `chiralSpinorV`. -/
theorem chiralSpinorV_def :
    chiralSpinorV = fun m pVec α s ↦
      (Real.cos (α / 2) : ℂ) • diracSpinorV m pVec s +
        (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorU m pVec (1 - s) := by rfl

/-- Evaluation of `chiralSpinorV`. -/
theorem chiralSpinorV_apply (m : ℝ) (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) :
    chiralSpinorV m pVec α s =
      (Real.cos (α / 2) : ℂ) • diracSpinorV m pVec s +
        (Complex.I * (Real.sin (α / 2) : ℂ)) • diracSpinorU m pVec (1 - s) := by rfl

/-- At `α = 0`, `chiralSpinorV` reduces to `diracSpinorV`. -/
@[simp]
theorem chiralSpinorV_zero (m : ℝ) (pVec : Fin 3 → ℝ) (s : Fin 2) :
    chiralSpinorV m pVec 0 s = diracSpinorV m pVec s := by
  simp [chiralSpinorV_apply]

/-- `u_s(p; α) = U(α) u_s(p; 0)`. -/
theorem chiralSpinorU_eq_chiralRotation (m : ℝ) (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) :
    chiralSpinorU m pVec α s = chiralRotation diracGamma α *ᵥ diracSpinorU m pVec s := by
  rw [chiralSpinorU_apply, chiralRotation_eq, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, γ5_mulVec_diracSpinorU]

/-- `v_s(p; α) = U(α) v_s(p; 0)`. -/
theorem chiralSpinorV_eq_chiralRotation (m : ℝ) (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) :
    chiralSpinorV m pVec α s = chiralRotation diracGamma α *ᵥ diracSpinorV m pVec s := by
  rw [chiralSpinorV_apply, chiralRotation_eq, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, γ5_mulVec_diracSpinorV]

/-- Non-vanishing of `chiralSpinorU m pVec α s` for `0 < m`. -/
theorem chiralSpinorU_ne_zero {m : ℝ} (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) (hm : 0 < m) :
    chiralSpinorU m pVec α s ≠ 0 := by
  rw [chiralSpinorU_eq_chiralRotation, ne_eq, chiralRotation_mulVec_eq_zero_iff]
  exact diracSpinorU_ne_zero pVec s hm

/-- Non-vanishing of `chiralSpinorV m pVec α s` for `0 < m`. -/
theorem chiralSpinorV_ne_zero {m : ℝ} (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) (hm : 0 < m) :
    chiralSpinorV m pVec α s ≠ 0 := by
  rw [chiralSpinorV_eq_chiralRotation, ne_eq, chiralRotation_mulVec_eq_zero_iff]
  exact diracSpinorV_ne_zero pVec s hm

/-- Positive-energy plane-wave CDE solution `ψ⁺(x; α) = u_s(p; α) e^{-i p ⋅ x}`. -/
noncomputable def psiPlusAlpha (m : ℝ) (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) :
    SpinorField :=
  fun x ↦ planeWavePlus (onShellMomentum m pVec) x • chiralSpinorU m pVec α s

/-- Unapplied defining equation for `psiPlusAlpha`. -/
theorem psiPlusAlpha_def :
    psiPlusAlpha = fun m pVec α s x ↦
      planeWavePlus (onShellMomentum m pVec) x • chiralSpinorU m pVec α s := by rfl

/-- Evaluation of `psiPlusAlpha`. -/
@[simp]
theorem psiPlusAlpha_apply (m : ℝ) (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) (x : Fin 4 → ℝ) :
    psiPlusAlpha m pVec α s x =
      planeWavePlus (onShellMomentum m pVec) x • chiralSpinorU m pVec α s := by rfl

/-- Negative-energy plane-wave CDE solution `ψ⁻(x; α) = v_s(p; α) e^{+i p ⋅ x}`. -/
noncomputable def psiMinusAlpha (m : ℝ) (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) :
    SpinorField :=
  fun x ↦ planeWaveMinus (onShellMomentum m pVec) x • chiralSpinorV m pVec α s

/-- Unapplied defining equation for `psiMinusAlpha`. -/
theorem psiMinusAlpha_def :
    psiMinusAlpha = fun m pVec α s x ↦
      planeWaveMinus (onShellMomentum m pVec) x • chiralSpinorV m pVec α s := by rfl

/-- Evaluation of `psiMinusAlpha`. -/
@[simp]
theorem psiMinusAlpha_apply (m : ℝ) (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) (x : Fin 4 → ℝ) :
    psiMinusAlpha m pVec α s x =
      planeWaveMinus (onShellMomentum m pVec) x • chiralSpinorV m pVec α s := by rfl

/-- `psiPlusAlpha` solves the Chiral Dirac Equation for `0 < m`. -/
theorem solvesCDE_psiPlusAlpha {m : ℝ} (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) (hm : 0 < m) :
    SolvesCDE diracGamma m α (psiPlusAlpha m pVec α s) := by
  have heq :
      psiPlusAlpha m pVec α s = fun x ↦ chiralRotation diracGamma α *ᵥ psiPlus0 m pVec s x := by
    ext x i
    rw [psiPlusAlpha_apply, psiPlus0_apply, Matrix.mulVec_smul, chiralSpinorU_eq_chiralRotation]
  rw [heq, solvesCDE_chiralRotation_iff]
  exact solvesDirac_psiPlus0 pVec s hm

/-- `psiMinusAlpha` solves the Chiral Dirac Equation for `0 < m`. -/
theorem solvesCDE_psiMinusAlpha {m : ℝ} (pVec : Fin 3 → ℝ) (α : ℝ) (s : Fin 2) (hm : 0 < m) :
    SolvesCDE diracGamma m α (psiMinusAlpha m pVec α s) := by
  have heq :
      psiMinusAlpha m pVec α s = fun x ↦ chiralRotation diracGamma α *ᵥ psiMinus0 m pVec s x := by
    ext x i
    rw [psiMinusAlpha_apply, psiMinus0_apply, Matrix.mulVec_smul, chiralSpinorV_eq_chiralRotation]
  rw [heq, solvesCDE_chiralRotation_iff]
  exact solvesDirac_psiMinus0 pVec s hm

end Papers.arxiv_2211_16411
