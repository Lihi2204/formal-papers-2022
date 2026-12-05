module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zulkarnain, H. Susanto, C. G. Antonopoulos,
   "Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou Lattices",
   arXiv:2212.05644, https://arxiv.org/abs/2212.05644v1, DOI:
   https://doi.org/10.1016/j.chaos.2022.112850. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Basic
public import Papers.arxiv_2212_05644.NonlinearDisorder
public import TauCeti.Geometry.Symplectic.Hamiltonian.Flow
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Symplectic Phase Space, Variational Equation, and Linearized FPUT Flow

Formalization of the Euclidean phase-space Hamiltonian vector field, non-Hamiltonian disordered
phase-space vector field, general variational ODE, and global symplectic linearized FPUT flow
(`α = 0`) from Section 5 (`\label{sec5}`, lines 554–570) of Zulkarnain, H. Susanto, and
C. G. Antonopoulos, *Energy-recurrence Breakdown and Chaos in Disordered Fermi-Pasta-Ulam-Tsingou
Lattices* (`arXiv:2212.05644v1`).

## Main declarations

* `Papers.arxiv_2212_05644.fputPhaseH`,
  `Papers.arxiv_2212_05644.hasFDerivAt_fputPhaseH`,
  `Papers.arxiv_2212_05644.hamiltonianVectorField_fputPhaseH`,
  `Papers.arxiv_2212_05644.isIntegralCurve_fputPhaseH_iff`: Euclidean phase-space FPUT-`α`
  Hamiltonian, Fréchet gradient, symplectic Hamiltonian vector field, and integral-curve
  equivalence with `IsFputSol`.
* `Papers.arxiv_2212_05644.nonlinDisorderPhaseVF`,
  `Papers.arxiv_2212_05644.nonlinDisorderPhaseVF_one`,
  `Papers.arxiv_2212_05644.isIntegralCurve_nonlinDisorderPhaseVF_iff`: non-Hamiltonian
  phase-space vector field for the nonlinear-only disordered lattice and homogeneous specialization.
* `Papers.arxiv_2212_05644.IsVariationalSol`,
  `Papers.arxiv_2212_05644.contDiff_fputPhaseH`,
  `Papers.arxiv_2212_05644.fputLinearVFCLM`,
  `Papers.arxiv_2212_05644.fputLinearFlow`,
  `Papers.arxiv_2212_05644.fputLinearFlow_conserves`,
  `Papers.arxiv_2212_05644.fputLinearFlow_preserves_symplectic`,
  `Papers.arxiv_2212_05644.fputLinearFlow_variational_isVariationalSol`,
  `Papers.arxiv_2212_05644.fputPhaseH_zero_const_of_isVariationalSol`: tangent variational
  equation, `C²` regularity, global harmonic symplectic flow, symplecticity, and variational energy
  invariance.

## Source correspondence

* `fput_csf_arXiv.tex`, Section 5 (`\label{sec5}`, lines 554–570):
  * Phase-space Hamiltonian dynamics and `\eqref{varnonlin}` phase flow: `fputPhaseH`,
    `hamiltonianVectorField_fputPhaseH`, `isIntegralCurve_fputPhaseH_iff`,
    `nonlinDisorderPhaseVF`, `isIntegralCurve_nonlinDisorderPhaseVF_iff`.
  * Variational ODE `\eqref{wode}` and linearized symplectic tangent dynamics: `IsVariationalSol`,
    `fputLinearFlow`, `fputLinearFlow_preserves_symplectic`,
    `fputLinearFlow_variational_isVariationalSol`, `fputPhaseH_zero_const_of_isVariationalSol`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2212_05644

/-! ### 1. Symplectic Phase Space, Hamiltonian Vector Field, and Integral Curves -/

section PhaseSpace

/-- FPUT-`α` Hamiltonian on Euclidean phase space `V × V` (`V = EuclideanSpace ℝ (Fin N)`). -/
noncomputable def fputPhaseH (N : ℕ) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) : ℝ :=
  fputHamiltonian α ((EuclideanSpace.equiv (Fin N) ℝ) z.1) ((EuclideanSpace.equiv (Fin N) ℝ) z.2)

/-- Definitional unfolding of `fputPhaseH`. -/
theorem fputPhaseH_def (N : ℕ) (α : ℝ) :
    fputPhaseH N α = fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      fputHamiltonian α ((EuclideanSpace.equiv (Fin N) ℝ) z.1)
        ((EuclideanSpace.equiv (Fin N) ℝ) z.2) := by
  rfl

/-- Evaluation formula for `fputPhaseH`. -/
@[simp, grind =]
theorem fputPhaseH_apply (N : ℕ) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    fputPhaseH N α z = fputHamiltonian α ((EuclideanSpace.equiv (Fin N) ℝ) z.1)
      ((EuclideanSpace.equiv (Fin N) ℝ) z.2) := by
  rfl

private lemma fputPhaseH_eq_half_norm_sq_add (N : ℕ) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    fputPhaseH N α z =
      (1 / 2 : ℝ) * ‖z.2‖ ^ 2 + fputPotential α ((EuclideanSpace.equiv (Fin N) ℝ) z.1) := by
  rw [fputPhaseH_apply, fputHamiltonian_apply, EuclideanSpace.real_norm_sq_eq]; rfl

/-- **Fréchet derivative of `fputPhaseH`**: coordinate gradients `-fputForce` in `q` and `p` in `p`.
-/
theorem hasFDerivAt_fputPhaseH (N : ℕ) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fputPhaseH N α)
      ((innerSL ℝ (-(EuclideanSpace.equiv (Fin N) ℝ).symm
          (fputForce α ((EuclideanSpace.equiv (Fin N) ℝ) z.1)))).coprod (innerSL ℝ z.2)) z := by
  have hkin := ((hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))
    (F := EuclideanSpace ℝ (Fin N)) (p := z)).norm_sq).const_mul (1 / 2 : ℝ)
  have hpot := (hasFDerivAt_fputPotential α ((EuclideanSpace.equiv (Fin N) ℝ) z.1)).comp z
    ((EuclideanSpace.equiv (Fin N) ℝ).hasFDerivAt.comp z hasFDerivAt_fst)
  rw [show fputPhaseH N α = (fun y : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      (1 / 2 : ℝ) * ‖y.2‖ ^ 2) + fun y ↦ fputPotential α ((EuclideanSpace.equiv (Fin N) ℝ) y.1)
    from funext fun y ↦ fputPhaseH_eq_half_norm_sq_add N α y]
  refine (hkin.add hpot).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply, inner_neg_left,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  have hsum : (∑ i : Fin N, -fputForce α ((EuclideanSpace.equiv (Fin N) ℝ) z.1) i *
        (EuclideanSpace.equiv (Fin N) ℝ) u.1 i) =
      ∑ x : Fin N, -(u.1.ofLp x * ((EuclideanSpace.equiv (Fin N) ℝ).symm
          (fputForce α ((EuclideanSpace.equiv (Fin N) ℝ) z.1))).ofLp x) :=
    Finset.sum_congr rfl fun i _ ↦ by
      change -fputForce α ((EuclideanSpace.equiv (Fin N) ℝ) z.1) i * u.1.ofLp i =
        -(u.1.ofLp i * fputForce α ((EuclideanSpace.equiv (Fin N) ℝ) z.1) i); ring
  rw [hsum, Finset.sum_neg_distrib, ← sub_eq_add_neg]; ring

/-- **Hamiltonian vector field of the FPUT-`α` lattice** wrt `TauCeti.stdSymplecticForm`. -/
@[simp]
theorem hamiltonianVectorField_fputPhaseH (N : ℕ) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N α) z =
      (z.2, (EuclideanSpace.equiv (Fin N) ℝ).symm
        (fputForce α ((EuclideanSpace.equiv (Fin N) ℝ) z.1))) := by
  simpa only [neg_neg] using
    TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_fputPhaseH N α z)

private lemma hasDerivAt_euclideanSpace_iff {N : ℕ}
    {q : ℝ → EuclideanSpace ℝ (Fin N)} {a : EuclideanSpace ℝ (Fin N)} {t : ℝ} :
    HasDerivAt q a t ↔ ∀ j : Fin N, HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin N) ℝ (q s)) j)
      ((EuclideanSpace.equiv (Fin N) ℝ a) j) t := by
  refine ⟨fun h ↦ hasDerivAt_pi.mp
    ((EuclideanSpace.equiv (Fin N) ℝ).hasFDerivAt.comp_hasDerivAt t h), fun h ↦ ?_⟩
  convert (EuclideanSpace.equiv (Fin N) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mpr h) using 1 <;> simp [Function.comp_def]

private lemma isIntegralCurve_phaseVF_iff {N : ℕ} {F : (Fin N → ℝ) → (Fin N → ℝ)}
    {q p : ℝ → EuclideanSpace ℝ (Fin N)} :
    IsIntegralCurve (fun t ↦ (q t, p t)) (fun _ z ↦ (z.2, (EuclideanSpace.equiv (Fin N) ℝ).symm
        (F ((EuclideanSpace.equiv (Fin N) ℝ) z.1)))) ↔
      ∀ t j, HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin N) ℝ (q s)) j)
          ((EuclideanSpace.equiv (Fin N) ℝ (p t)) j) t ∧
        HasDerivAt (fun s ↦ (EuclideanSpace.equiv (Fin N) ℝ (p s)) j)
          (F ((EuclideanSpace.equiv (Fin N) ℝ) (q t)) j) t := by
  refine ⟨fun h t j ↦ ?_, fun h t ↦ ?_⟩
  · have hq : HasDerivAt q (p t) t := by
      convert (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))
        (F := EuclideanSpace ℝ (Fin N))).comp_hasDerivAt t (h t) <;> rfl
    have hp : HasDerivAt p ((EuclideanSpace.equiv (Fin N) ℝ).symm
        (F ((EuclideanSpace.equiv (Fin N) ℝ) (q t)))) t := by
      convert (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))
        (F := EuclideanSpace ℝ (Fin N))).comp_hasDerivAt t (h t) <;> rfl
    exact ⟨hasDerivAt_euclideanSpace_iff.mp hq j, by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        hasDerivAt_euclideanSpace_iff.mp hp j⟩
  · exact (hasDerivAt_euclideanSpace_iff.mpr fun j ↦ (h t j).1).prodMk
      (hasDerivAt_euclideanSpace_iff.mpr fun j ↦ by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using (h t j).2)

/-- **Hamiltonian integral-curve equivalence**: `(q, p)` is an integral curve of the Hamiltonian
vector field of `fputPhaseH N α` iff its coordinate representation solves `IsFputSol N α`. -/
theorem isIntegralCurve_fputPhaseH_iff {N : ℕ} {α : ℝ} {q p : ℝ → EuclideanSpace ℝ (Fin N)} :
    IsIntegralCurve (fun t ↦ (q t, p t))
        (fun _ z ↦
          (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
            (fputPhaseH N α) z) ↔
      IsFputSol N α (fun t ↦ EuclideanSpace.equiv (Fin N) ℝ (q t))
        (fun t ↦ EuclideanSpace.equiv (Fin N) ℝ (p t)) := by
  simp_rw [hamiltonianVectorField_fputPhaseH, isIntegralCurve_phaseVF_iff, isFputSol_iff]

/-- Non-Hamiltonian phase-space vector field for the nonlinear-only disordered FPUT lattice. -/
noncomputable def nonlinDisorderPhaseVF (N : ℕ) (α : ℝ) (v : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) :=
  (z.2, (EuclideanSpace.equiv (Fin N) ℝ).symm
    (nonlinDisorderForce α v ((EuclideanSpace.equiv (Fin N) ℝ) z.1)))

/-- Definitional unfolding of `nonlinDisorderPhaseVF`. -/
theorem nonlinDisorderPhaseVF_def (N : ℕ) (α : ℝ) (v : Fin N → ℝ) :
    nonlinDisorderPhaseVF N α v = fun z ↦ (z.2, (EuclideanSpace.equiv (Fin N) ℝ).symm
      (nonlinDisorderForce α v ((EuclideanSpace.equiv (Fin N) ℝ) z.1))) := by
  rfl

/-- Evaluation formula for `nonlinDisorderPhaseVF`. -/
@[simp, grind =]
theorem nonlinDisorderPhaseVF_apply (N : ℕ) (α : ℝ) (v : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    nonlinDisorderPhaseVF N α v z = (z.2, (EuclideanSpace.equiv (Fin N) ℝ).symm
      (nonlinDisorderForce α v ((EuclideanSpace.equiv (Fin N) ℝ) z.1))) := by
  rfl

/-- Homogeneous specialization (`v = fun _ ↦ 1`) recovers the Hamiltonian vector field. -/
theorem nonlinDisorderPhaseVF_one (N : ℕ) (α : ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    nonlinDisorderPhaseVF N α (fun _ ↦ 1) z =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N α) z := by
  rw [nonlinDisorderPhaseVF_apply, hamiltonianVectorField_fputPhaseH]
  congr 2; ext j; exact nonlinDisorderForce_one α ((EuclideanSpace.equiv (Fin N) ℝ) z.1) j

/-- Integral-curve equivalence between `nonlinDisorderPhaseVF N α v` and
`IsNonlinDisorderSol N α v`. -/
theorem isIntegralCurve_nonlinDisorderPhaseVF_iff {N : ℕ} {α : ℝ} {v : Fin N → ℝ}
    {q p : ℝ → EuclideanSpace ℝ (Fin N)} :
    IsIntegralCurve (fun t ↦ (q t, p t)) (fun _ z ↦ nonlinDisorderPhaseVF N α v z) ↔
      IsNonlinDisorderSol N α v (fun t ↦ EuclideanSpace.equiv (Fin N) ℝ (q t))
        (fun t ↦ EuclideanSpace.equiv (Fin N) ℝ (p t)) := by
  simp_rw [nonlinDisorderPhaseVF_apply, isIntegralCurve_phaseVF_iff, isNonlinDisorderSol_iff]

end PhaseSpace

/-! ### 2. Variational Equation and Linearized Symplectic FPUT Flow (`α = 0`) -/

section Variational

/-- **Tangent variational ODE**: `w'(t) = Df(γ t)(w t)` along a reference trajectory `γ` for all
`t : ℝ`. -/
def IsVariationalSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (γ w : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt w (fderiv ℝ f (γ t) (w t)) t

/-- Definitional unfolding of `IsVariationalSol`. -/
theorem isVariationalSol_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (γ w : ℝ → E) :
    IsVariationalSol f γ w = ∀ t : ℝ, HasDerivAt w (fderiv ℝ f (γ t) (w t)) t := by
  rfl

/-- Characterization of `IsVariationalSol`. -/
@[simp, grind =]
theorem isVariationalSol_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (γ w : ℝ → E) :
    IsVariationalSol f γ w ↔ ∀ t : ℝ, HasDerivAt w (fderiv ℝ f (γ t) (w t)) t := by
  rfl

/-- Smoothness (`C²`) of `fputPhaseH N α` on Euclidean phase space. -/
theorem contDiff_fputPhaseH (N : ℕ) (α : ℝ) : ContDiff ℝ 2 (fputPhaseH N α) := by
  let padCLM : ℕ → (Fin N → ℝ) →L[ℝ] ℝ := fun k ↦ if h : 1 ≤ k ∧ k ≤ N then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) ⟨k - 1, by omega⟩ else 0
  let stretchCLM : Fin (N + 1) → (Fin N → ℝ) →L[ℝ] ℝ := fun j ↦ padCLM (j.1 + 1) - padCLM j.1
  have hstretch : ∀ j x, stretchCLM j x = bondStretch x j := fun j x ↦ by
    have hp : ∀ k, padCLM k x = padDisp x k := fun k ↦ by
      dsimp [padCLM]; rw [padDisp_apply]; split_ifs <;> rfl
    simp [stretchCLM, hp, bondStretch_apply]
  have hkin : ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2) :=
    contDiff_const.mul (contDiff_snd.norm_sq ℝ)
  have hterm : ∀ j : Fin (N + 1), ContDiff ℝ 2
      (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        (1 / 2 : ℝ) * (stretchCLM j ((EuclideanSpace.equiv (Fin N) ℝ) z.1)) ^ 2 +
          (α / 3) * (stretchCLM j ((EuclideanSpace.equiv (Fin N) ℝ) z.1)) ^ 3) := fun j ↦ by
    have hb : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        stretchCLM j ((EuclideanSpace.equiv (Fin N) ℝ) z.1)) :=
      (stretchCLM j).contDiff.comp ((EuclideanSpace.equiv (Fin N) ℝ).contDiff.comp contDiff_fst)
    have hc1 : ContDiff ℝ 2 (fun _ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      (1 / 2 : ℝ)) := contDiff_const
    have hc2 : ContDiff ℝ 2 (fun _ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      α / 3) := contDiff_const
    exact (hc1.mul (hb.pow 2)).add (hc2.mul (hb.pow 3))
  have hpot : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      fputPotential α ((EuclideanSpace.equiv (Fin N) ℝ) z.1)) := by
    simpa only [fputPotential_apply, hstretch] using ContDiff.sum fun j _ ↦ hterm j
  simpa only [← fputPhaseH_eq_half_norm_sq_add] using hkin.add hpot

/-- Smoothness (`C²`) of the harmonic FPUT Hamiltonian `fputPhaseH N 0`. -/
theorem contDiff_fputPhaseH_zero (N : ℕ) : ContDiff ℝ 2 (fputPhaseH N 0) :=
  contDiff_fputPhaseH N 0

/-- Continuous linear map realizing the harmonic (`α = 0`) FPUT Hamiltonian vector field. -/
noncomputable def fputLinearVFCLM (N : ℕ) :
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) →L[ℝ]
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
  let heq : ∀ y : Fin N → ℝ, (WithLp.equiv 2 (Fin N → ℝ)).toFun
      ((EuclideanSpace.equiv (Fin N) ℝ).symm y) = y := fun _ ↦ rfl
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (z.2, (EuclideanSpace.equiv (Fin N) ℝ).symm
        (fputForce 0 ((EuclideanSpace.equiv (Fin N) ℝ) z.1)))
      map_add' := fun z₁ z₂ ↦ by
        refine Prod.ext rfl (congrArg (EuclideanSpace.equiv (Fin N) ℝ).symm ?_); ext j
        simp only [fputForce_apply, heq, Prod.fst_add, map_add, bondStretch_add, Pi.add_apply,
          zero_mul, add_zero, sub_zero]; ring
      map_smul' := fun c z ↦ by
        refine Prod.ext rfl (congrArg (EuclideanSpace.equiv (Fin N) ℝ).symm ?_); ext j
        simp only [fputForce_apply, heq, Prod.smul_fst, map_smul, bondStretch_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, zero_mul, add_zero, sub_zero]; ring }

/-- Evaluation of `fputLinearVFCLM`. -/
@[simp, grind =]
theorem fputLinearVFCLM_apply (N : ℕ) (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    fputLinearVFCLM N z = (z.2, (EuclideanSpace.equiv (Fin N) ℝ).symm
      (fputForce 0 ((EuclideanSpace.equiv (Fin N) ℝ) z.1))) := by
  rfl

/-- At `α = 0`, the FPUT Hamiltonian vector field equals `fputLinearVFCLM N`. -/
theorem hamiltonianVectorField_fputPhaseH_zero (N : ℕ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N 0) z = fputLinearVFCLM N z := by
  rw [hamiltonianVectorField_fputPhaseH, fputLinearVFCLM_apply]

/-- Explicit global Lipschitz constant `‖fputLinearVFCLM N‖₊` for the harmonic FPUT field. -/
theorem lipschitzWith_fputLinearVF (N : ℕ) :
    LipschitzWith ‖fputLinearVFCLM N‖₊
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N 0)) := by
  simpa only [show
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N 0) = fputLinearVFCLM N from
    funext (hamiltonianVectorField_fputPhaseH_zero N)] using (fputLinearVFCLM N).lipschitzWith

/-- Existence of a global Lipschitz constant for the harmonic FPUT Hamiltonian vector field. -/
theorem exists_lipschitzWith_fputLinearVF (N : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N 0)) :=
  ⟨‖fputLinearVFCLM N‖₊, lipschitzWith_fputLinearVF N⟩

/-- Global Hamiltonian flow of the harmonic (`α = 0`) FPUT lattice. -/
noncomputable def fputLinearFlow (N : ℕ) :
    Flow ℝ (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
  (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianFlow
    (fputPhaseH N 0) (lipschitzWith_fputLinearVF N)

/-- Definitional unfolding of `fputLinearFlow`. -/
theorem fputLinearFlow_def (N : ℕ) :
    fputLinearFlow N =
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianFlow
        (fputPhaseH N 0) (lipschitzWith_fputLinearVF N) := by
  rfl

/-- Orbits of `fputLinearFlow N` solve Hamilton's equation for `fputPhaseH N 0`. -/
theorem hasDerivAt_fputLinearFlow (N : ℕ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (fun s ↦ fputLinearFlow N s z)
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N 0) (fputLinearFlow N t z)) t := by
  rw [fputLinearFlow_def]
  exact TauCeti.SymplecticForm.hasDerivAt_hamiltonianFlow _ _ _ z t

/-- **Energy conservation along the harmonic FPUT flow**. -/
theorem fputLinearFlow_conserves (N : ℕ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    fputPhaseH N 0 (fputLinearFlow N t z) = fputPhaseH N 0 z := by
  rw [fputLinearFlow_def]
  exact TauCeti.SymplecticForm.hamiltonianFlow_conserves _ _ _ t z

/-- **Symplecticity of the linearized FPUT flow**: `fderiv ℝ (fputLinearFlow N t) z` preserves
`TauCeti.stdSymplecticForm`. -/
theorem fputLinearFlow_preserves_symplectic (N : ℕ) (t : ℝ)
    (z u v : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    TauCeti.stdSymplecticForm (fderiv ℝ (fputLinearFlow N t) z u)
        (fderiv ℝ (fputLinearFlow N t) z v) = TauCeti.stdSymplecticForm u v := by
  rw [fputLinearFlow_def]
  exact TauCeti.SymplecticForm.apply_fderiv_hamiltonianFlow _ _ (lipschitzWith_fputLinearVF N)
    (contDiff_fputPhaseH_zero N) t z u v

/-- **Tangent map solves the variational ODE**: `t ↦ D(fputLinearFlow N t)(z) w₀` satisfies
`IsVariationalSol` for the harmonic Hamiltonian vector field. -/
theorem fputLinearFlow_variational_isVariationalSol (N : ℕ)
    (z w₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    IsVariationalSol
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N 0))
      (fun t ↦ fputLinearFlow N t z) (fun t ↦ fderiv ℝ (fputLinearFlow N t) z w₀) := by
  rw [isVariationalSol_iff]
  intro t
  have hXs : ContDiff ℝ 1
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N 0)) :=
    TauCeti.SymplecticForm.contDiff_hamiltonianVectorField _ (contDiff_fputPhaseH_zero N)
  rw [fputLinearFlow_def, TauCeti.SymplecticForm.hamiltonianFlow_eq]
  exact TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply (lipschitzWith_fputLinearVF N) hXs z w₀ t

/-- Any variational solution `w` of the harmonic FPUT field conserves `fputPhaseH N 0 (w t)`. -/
theorem fputPhaseH_zero_const_of_isVariationalSol {N : ℕ}
    {γ w : ℝ → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)}
    (hw : IsVariationalSol
      ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N 0)) γ w) (t : ℝ) :
    fputPhaseH N 0 (w t) = fputPhaseH N 0 (w 0) := by
  have hvf :
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N 0) = fputLinearVFCLM N :=
    funext (hamiltonianVectorField_fputPhaseH_zero N)
  have hcurve : IsIntegralCurve w (fun _ z ↦
      (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin N))).hamiltonianVectorField
        (fputPhaseH N 0) z) := fun s ↦ by
    simpa only [hvf, (fputLinearVFCLM N).fderiv] using (isVariationalSol_iff _ _ _).mp hw s
  exact fputHamiltonian_const_of_isFputSol (isIntegralCurve_fputPhaseH_iff.mp hcurve) t

end Variational

end Papers.arxiv_2212_05644
