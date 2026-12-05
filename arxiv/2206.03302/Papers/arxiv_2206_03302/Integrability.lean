module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "Analytic
   solution and Noether symmetries for the hyperbolic inflationary model in the Jordan frame",
   arXiv:2206.03302 (v1), https://arxiv.org/abs/2206.03302, DOI:
   https://doi.org/10.3390/universe8060325. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03302.Defs
public import Papers.arxiv_2206_03302.NoetherFramework
public import Papers.arxiv_2206_03302.NoetherSymmetries
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Manifold.Opens

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.RegularValue.Open

/-!
# Hamiltonian Formulation, Liouville Integrability, and Superintegrability

Formalizes the Hamiltonian formulation, Legendre equivalence with `noetherIntegral`, Poisson-bracket
involution, Liouville complete integrability (`TauCeti.SmoothTwoForm.IsIntegrableSystem`), and
superintegrability (Section 3, `main.tex` lines 419–429) for
Models A and B of `arXiv:2206.03302v1` on `positivePhaseSpace` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03302.minisuperspaceInvMatrix`: Inverse minisuperspace metric `G⁻¹(q)`.
* `Papers.arxiv_2206_03302.legendreTransform`, `Papers.arxiv_2206_03302.legendreInvTransform`:
  Mutual-inverse Legendre transformations between velocity and momentum phase spaces.
* `Papers.arxiv_2206_03302.jordanHamiltonian`: Canonical Hamiltonian `H(q, p)` agreeing with
  `jordanEnergy` along `legendreTransform`.
* `Papers.arxiv_2206_03302.jordanSymplecticForm`: Canonical symplectic two-form on
  `positivePhaseSpace`, pulled back from `TauCeti.stdSymplecticForm.constSmooth`.
* `Papers.arxiv_2206_03302.modelAHam`, `phaseIX2`, `phaseIX3`, `phaseIX4`, `modelBHam`,
  `phaseIX3Bar`, `phaseIX4Bar`: Phase-space observables matching `noetherIntegral` along
  `legendreTransform`.
* `Papers.arxiv_2206_03302.modelA_isIntegrableSystem`,
  `Papers.arxiv_2206_03302.modelB_isIntegrableSystem`: Liouville complete integrability of
  Models A and B via `TauCeti.SmoothTwoForm.IsIntegrableSystem`.
* `Papers.arxiv_2206_03302.modelA_superintegrable`,
  `Papers.arxiv_2206_03302.modelB_superintegrable`: Independent fourth first integrals
  establishing superintegrability via `IsIntegrableSystem.ker_mfderiv_le_ker_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_03302

open ContinuousLinearMap Filter Matrix RealInnerProductSpace Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Euclidean Inner Product, Coordinate Smoothness, and Derivative Helpers -/

private lemma inner_euclidean3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma innerSL_apply3 (u w : EuclideanSpace ℝ (Fin 3)) :
    innerSL ℝ u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
  simp [inner_euclidean3]

private lemma qCoord_eq_clm (i : Fin 3) :
    (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.1 i) =
      (coordProj i).comp (fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
  funext fun z ↦ (coordProj_apply i z.1).symm

private lemma pCoord_eq_clm (i : Fin 3) :
    (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.2 i) =
      (coordProj i).comp (snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :=
  funext fun z ↦ (coordProj_apply i z.2).symm

private lemma hasFDerivAt_qCoord (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.1 i)
      ((coordProj i).comp (fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) x := by
  rw [qCoord_eq_clm i]
  exact ((coordProj i).comp (fst ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)))).hasFDerivAt

private lemma hasFDerivAt_pCoord (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ z.2 i)
      ((coordProj i).comp (snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) x := by
  rw [pCoord_eq_clm i]
  exact ((coordProj i).comp (snd ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)))).hasFDerivAt

private lemma hasFDerivAt_coprod_innerSL
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {L : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    {a b : EuclideanSpace ℝ (Fin 3)} (hf : HasFDerivAt f L x)
    (hL : ∀ dq dp : EuclideanSpace ℝ (Fin 3), L (dq, dp) = ⟪a, dq⟫_ℝ + ⟪b, dp⟫_ℝ) :
    HasFDerivAt f ((innerSL ℝ a).coprod (innerSL ℝ b)) x := by
  refine hf.congr_fderiv (ContinuousLinearMap.ext fun ⟨dq, dp⟩ ↦ ?_)
  rw [hL dq dp]; simp

private abbrev posPhaseSet : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  (positiveConfigDomain : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ Set.univ

private lemma isOpen_posPhaseSet : IsOpen posPhaseSet :=
  positiveConfigDomain.isOpen.prod isOpen_univ

private lemma mem_posPhaseSet_iff
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    x ∈ posPhaseSet ↔ 0 < x.1 0 ∧ 0 < x.1 1 := by
  simp [posPhaseSet, mem_positiveConfigDomain_iff]

private lemma contDiffOn_qCoord (i : Fin 3) :
    ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.1 i) posPhaseSet := by
  rw [qCoord_eq_clm i]
  exact ((coordProj i).comp (fst ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)))).contDiff.contDiffOn

private lemma contDiffOn_pCoord (i : Fin 3) :
    ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.2 i) posPhaseSet := by
  rw [pCoord_eq_clm i]
  exact ((coordProj i).comp (snd ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)))).contDiff.contDiffOn

private lemma contDiffOn_q_rpow (i : Fin 3)
    (hi : ∀ x ∈ posPhaseSet, x.1 i ≠ 0) (r : ℝ) :
    ContDiffOn ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ x.1 i ^ r) posPhaseSet :=
  fun x hx ↦ by
    have hr : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ r) (x.1 i) :=
      Real.contDiffAt_rpow_const_of_ne (hi x hx)
    exact (hr.comp x ((contDiffOn_qCoord i).contDiffAt
      (isOpen_posPhaseSet.mem_nhds hx))).contDiffWithinAt

private lemma contMDiff_on_positivePhaseSpace
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiffOn ℝ ∞ f posPhaseSet) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
      (f ∘ Subtype.val : positivePhaseSpace → ℝ) := fun x ↦
  (hf.contDiffAt (isOpen_posPhaseSet.mem_nhds
    ((mem_posPhaseSet_iff x.1).mpr ((mem_positivePhaseSpace_iff x.1).mp x.2)))).contMDiffAt.comp
      x (contMDiff_subtype_val x)

private lemma map_zero_pair
    (L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) :
    L (0, v) = v 0 • L (0, mkConfig 1 0 0) + v 1 • L (0, mkConfig 0 1 0) +
      v 2 • L (0, mkConfig 0 0 1) := by
  have hv : ((0 : ℝ), v) = v 0 • ((0 : ℝ), mkConfig 1 0 0) +
      v 1 • ((0 : ℝ), mkConfig 0 1 0) + v 2 • ((0 : ℝ), mkConfig 0 0 1) := by
    refine Prod.ext (by simp) ?_
    ext i
    fin_cases i <;> simp [mkConfig_apply]
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul]

/-! ### 2. Inverse Minisuperspace Metric, Legendre Transform, and Hamiltonian -/

/-- Inverse minisuperspace metric matrix `G⁻¹(q)` for `minisuperspaceMatrix`. -/
def minisuperspaceInvMatrix (ωBD : ℝ) (F : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![ωBD / (3 * q 0 * q 1 * (3 + 2 * ωBD)), 1 / (q 0 ^ 2 * (3 + 2 * ωBD)), 0],
    ![1 / (q 0 ^ 2 * (3 + 2 * ωBD)), -2 * q 1 / (q 0 ^ 3 * (3 + 2 * ωBD)), 0],
    ![0, 0, -1 / (q 0 ^ 3 * F (q 1) ^ 2)]
  ]

lemma minisuperspaceInvMatrix_apply (ωBD : ℝ) (F : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    minisuperspaceInvMatrix ωBD F q i j =
      ![![ωBD / (3 * q 0 * q 1 * (3 + 2 * ωBD)), 1 / (q 0 ^ 2 * (3 + 2 * ωBD)), 0],
        ![1 / (q 0 ^ 2 * (3 + 2 * ωBD)), -2 * q 1 / (q 0 ^ 3 * (3 + 2 * ωBD)), 0],
        ![0, 0, -1 / (q 0 ^ 3 * F (q 1) ^ 2)]] i j := by rfl

lemma minisuperspaceInvMatrix_isSymm (ωBD : ℝ) (F : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) : (minisuperspaceInvMatrix ωBD F q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma three_add_mul_two_ne_zero {ωBD : ℝ} (hω : 3 + 2 * ωBD ≠ 0) : 3 + ωBD * 2 ≠ 0 := by
  rwa [mul_comm]

/-- Right-inverse identity `G(q) * G⁻¹(q) = 1` on the nondegenerate locus. -/
theorem minisuperspaceMatrix_mul_inv (ωBD : ℝ) (F : ℝ → ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0) (hF : F (q 1) ≠ 0) (hω : 3 + 2 * ωBD ≠ 0) :
    minisuperspaceMatrix ωBD F q * minisuperspaceInvMatrix ωBD F q = 1 := by
  have hω2 := three_add_mul_two_ne_zero hω
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, minisuperspaceMatrix_apply,
      minisuperspaceInvMatrix_apply, div_eq_mul_inv] <;>
    field_simp [hq0, hq1, hF, hω, hω2] <;> ring

/-- Left-inverse identity `G⁻¹(q) * G(q) = 1` on the nondegenerate locus. -/
theorem minisuperspaceInv_mul_matrix (ωBD : ℝ) (F : ℝ → ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0) (hF : F (q 1) ≠ 0) (hω : 3 + 2 * ωBD ≠ 0) :
    minisuperspaceInvMatrix ωBD F q * minisuperspaceMatrix ωBD F q = 1 := by
  have hω2 := three_add_mul_two_ne_zero hω
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, minisuperspaceMatrix_apply,
      minisuperspaceInvMatrix_apply, div_eq_mul_inv] <;>
    field_simp [hq0, hq1, hF, hω, hω2] <;> ring

/-- Legendre transform `(q, v) ↦ (q, G(q) v)` mapping velocity phase space to canonical momenta. -/
def legendreTransform (ωBD : ℝ) (F : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (x.1, WithLp.toLp 2 ((minisuperspaceMatrix ωBD F x.1).mulVec x.2))

lemma legendreTransform_apply (ωBD : ℝ) (F : ℝ → ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    legendreTransform ωBD F (q, v) =
      (q, mkConfig (6 * q 0 * q 1 * v 0 + 3 * q 0 ^ 2 * v 1)
        (3 * q 0 ^ 2 * v 0 - ωBD / q 1 * q 0 ^ 3 * v 1) (-q 0 ^ 3 * F (q 1) ^ 2 * v 2)) := by
  ext i
  · rfl
  · simp only [legendreTransform, mkConfig_apply, mulVec, dotProduct, Fin.sum_univ_three,
      minisuperspaceMatrix_apply]
    fin_cases i <;> simp; ring

/-- Inverse Legendre transform `(q, p) ↦ (q, G⁻¹(q) p)` recovering velocities from momenta. -/
def legendreInvTransform (ωBD : ℝ) (F : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (x.1, WithLp.toLp 2 ((minisuperspaceInvMatrix ωBD F x.1).mulVec x.2))

lemma legendreInvTransform_apply (ωBD : ℝ) (F : ℝ → ℝ) (q p : EuclideanSpace ℝ (Fin 3)) :
    legendreInvTransform ωBD F (q, p) =
      (q, mkConfig
        (ωBD / (3 * q 0 * q 1 * (3 + 2 * ωBD)) * p 0 + 1 / (q 0 ^ 2 * (3 + 2 * ωBD)) * p 1)
        (1 / (q 0 ^ 2 * (3 + 2 * ωBD)) * p 0 - 2 * q 1 / (q 0 ^ 3 * (3 + 2 * ωBD)) * p 1)
        (-1 / (q 0 ^ 3 * F (q 1) ^ 2) * p 2)) := by
  ext i
  · rfl
  · simp only [legendreInvTransform, mkConfig_apply, mulVec, dotProduct, Fin.sum_univ_three,
      minisuperspaceInvMatrix_apply]
    fin_cases i <;> simp; ring

/-- `legendreInvTransform` is a left inverse to `legendreTransform` on the nondegenerate locus. -/
theorem legendreInvTransform_legendreTransform (ωBD : ℝ) (F : ℝ → ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0)
    (hF : F (q 1) ≠ 0) (hω : 3 + 2 * ωBD ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    legendreInvTransform ωBD F (legendreTransform ωBD F (q, v)) = (q, v) := by
  have hω2 := three_add_mul_two_ne_zero hω
  ext i
  · rfl
  · rw [legendreTransform_apply, legendreInvTransform_apply]
    simp only [mkConfig_apply, div_eq_mul_inv, mul_inv]
    fin_cases i <;> simp <;> field_simp [hq0, hq1, hF, hω, hω2] <;> ring

/-- `legendreInvTransform` is a right inverse to `legendreTransform` on the nondegenerate
locus. -/
theorem legendreTransform_legendreInvTransform (ωBD : ℝ) (F : ℝ → ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0)
    (hF : F (q 1) ≠ 0) (hω : 3 + 2 * ωBD ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    legendreTransform ωBD F (legendreInvTransform ωBD F (q, p)) = (q, p) := by
  have hω2 := three_add_mul_two_ne_zero hω
  ext i
  · rfl
  · rw [legendreInvTransform_apply, legendreTransform_apply]
    simp only [mkConfig_apply, div_eq_mul_inv, mul_inv]
    fin_cases i <;> simp <;> field_simp [hq0, hq1, hF, hω, hω2] <;> ring

/-- Pairing with canonical momentum `p = (legendreTransform ωBD F (q, v)).2` equals the velocity
partial derivative `jordanVelDerivLM`. -/
theorem inner_legendreTransform_eq_jordanVelDerivLM (ωBD : ℝ) (F : ℝ → ℝ)
    (q v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪(legendreTransform ωBD F (q, v)).2, w⟫_ℝ = jordanVelDerivLM ωBD F q v w := by
  rw [legendreTransform_apply, inner_euclidean3, jordanVelDerivLM_apply]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Canonical minisuperspace Hamiltonian `H(q, p) = (1/2) pᵀ G⁻¹(q) p - a³ V(φ)`. -/
def jordanHamiltonian (ωBD : ℝ) (F V : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * dotProduct x.2 ((minisuperspaceInvMatrix ωBD F x.1).mulVec x.2) -
    x.1 0 ^ 3 * V (x.1 1)

lemma jordanHamiltonian_def (ωBD : ℝ) (F V : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    jordanHamiltonian ωBD F V x =
      (1 / 2 : ℝ) * dotProduct x.2 ((minisuperspaceInvMatrix ωBD F x.1).mulVec x.2) -
        x.1 0 ^ 3 * V (x.1 1) := by rfl

@[simp]
lemma jordanHamiltonian_apply (ωBD : ℝ) (F V : ℝ → ℝ) (q p : EuclideanSpace ℝ (Fin 3)) :
    jordanHamiltonian ωBD F V (q, p) =
      (1 / 2 : ℝ) * dotProduct p ((minisuperspaceInvMatrix ωBD F q).mulVec p) -
        q 0 ^ 3 * V (q 1) := by rfl

private lemma jordanHamiltonian_eq (ωBD : ℝ) (F V : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    jordanHamiltonian ωBD F V x =
      ωBD / (6 * (3 + 2 * ωBD)) * (x.2 0 ^ 2 / (x.1 0 * x.1 1)) +
        1 / (3 + 2 * ωBD) * (x.2 0 * x.2 1 / x.1 0 ^ 2) -
        1 / (3 + 2 * ωBD) * (x.1 1 * x.2 1 ^ 2 / x.1 0 ^ 3) -
        (1 / 2 : ℝ) * (x.2 2 ^ 2 / (x.1 0 ^ 3 * F (x.1 1) ^ 2)) - x.1 0 ^ 3 * V (x.1 1) := by
  simp only [jordanHamiltonian_def, dotProduct, mulVec, Fin.sum_univ_three,
    minisuperspaceInvMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    div_eq_mul_inv, mul_inv]
  ring

/-- **Legendre equivalence**: `jordanHamiltonian` pulled back by `legendreTransform` equals
`jordanEnergy`. -/
theorem jordanHamiltonian_legendreTransform (ωBD : ℝ) (F V : ℝ → ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0)
    (hω : 3 + 2 * ωBD ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    jordanHamiltonian ωBD F V (legendreTransform ωBD F (q, v)) = jordanEnergy ωBD F V (q, v) := by
  have hω2 := three_add_mul_two_ne_zero hω
  rw [jordanHamiltonian_eq, legendreTransform_apply, jordanEnergy_apply]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    div_eq_mul_inv, mul_inv]
  field_simp [hq0, hq1, hω, hω2]; ring

private lemma contDiffOn_jordanHamiltonian (ωBD : ℝ) {F V : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioi 0)) (hV : ContDiffOn ℝ ∞ V (Ioi 0))
    (hFne : ∀ φ ∈ Ioi 0, F φ ≠ 0) :
    ContDiffOn ℝ ∞ (jordanHamiltonian ωBD F V) posPhaseSet := by
  rw [show jordanHamiltonian ωBD F V = fun x ↦
      ωBD / (6 * (3 + 2 * ωBD)) * (x.2 0 ^ 2 / (x.1 0 * x.1 1)) +
        1 / (3 + 2 * ωBD) * (x.2 0 * x.2 1 / x.1 0 ^ 2) -
        1 / (3 + 2 * ωBD) * (x.1 1 * x.2 1 ^ 2 / x.1 0 ^ 3) -
        (1 / 2 : ℝ) * (x.2 2 ^ 2 / (x.1 0 ^ 3 * F (x.1 1) ^ 2)) - x.1 0 ^ 3 * V (x.1 1) from
      funext (jordanHamiltonian_eq ωBD F V)]
  have hq0 := contDiffOn_qCoord 0; have hq1 := contDiffOn_qCoord 1
  have hp0 := contDiffOn_pCoord 0; have hp1 := contDiffOn_pCoord 1
  have hp2 := contDiffOn_pCoord 2
  have hpos : ∀ x ∈ posPhaseSet, x.1 0 ≠ 0 ∧ x.1 1 ≠ 0 ∧ F (x.1 1) ≠ 0 := fun x hx ↦
    let h := (mem_posPhaseSet_iff x).mp hx
    ⟨h.1.ne', h.2.ne', hFne _ h.2⟩
  have hFc := hF.comp hq1 (fun x hx ↦ ((mem_posPhaseSet_iff x).mp hx).2)
  have hVc := hV.comp hq1 (fun x hx ↦ ((mem_posPhaseSet_iff x).mp hx).2)
  exact (((((contDiffOn_const (c := ωBD / (6 * (3 + 2 * ωBD)))).mul
      ((hp0.pow 2).div (hq0.mul hq1) fun x hx ↦
        mul_ne_zero (hpos x hx).1 (hpos x hx).2.1)).add
    ((contDiffOn_const (c := 1 / (3 + 2 * ωBD))).mul
      ((hp0.mul hp1).div (hq0.pow 2) fun x hx ↦ pow_ne_zero 2 (hpos x hx).1))).sub
    ((contDiffOn_const (c := 1 / (3 + 2 * ωBD))).mul
      ((hq1.mul (hp1.pow 2)).div (hq0.pow 3) fun x hx ↦ pow_ne_zero 3 (hpos x hx).1))).sub
    ((contDiffOn_const (c := (1 / 2 : ℝ))).mul
      ((hp2.pow 2).div ((hq0.pow 3).mul (hFc.pow 2)) fun x hx ↦
        mul_ne_zero (pow_ne_zero 3 (hpos x hx).1) (pow_ne_zero 2 (hpos x hx).2.2)))).sub
    ((hq0.pow 3).mul hVc)

private lemma hasFDerivAt_jordanHamiltonian (ωBD : ℝ) {F V : ℝ → ℝ} {F' V' : ℝ}
    {q p : EuclideanSpace ℝ (Fin 3)} (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0)
    (hF0 : F (q 1) ≠ 0) (hω : 3 + 2 * ωBD ≠ 0)
    (hF : HasDerivAt F F' (q 1)) (hV : HasDerivAt V V' (q 1)) :
    let v := (legendreInvTransform ωBD F (q, p)).2
    let a := mkConfig
      (-(jordanPosDerivLM ωBD (F (q 1)) F' (V (q 1)) V' q v (mkConfig 1 0 0)))
      (-(jordanPosDerivLM ωBD (F (q 1)) F' (V (q 1)) V' q v (mkConfig 0 1 0))) 0
    HasFDerivAt (jordanHamiltonian ωBD F V) ((innerSL ℝ a).coprod (innerSL ℝ v)) (q, p) := by
  intro v a
  have hω2 := three_add_mul_two_ne_zero hω
  have hq0d := hasFDerivAt_qCoord 0 (q, p); have hq1d := hasFDerivAt_qCoord 1 (q, p)
  have hp0d := hasFDerivAt_pCoord 0 (q, p); have hp1d := hasFDerivAt_pCoord 1 (q, p)
  have hp2d := hasFDerivAt_pCoord 2 (q, p)
  have hFc := hF.comp_hasFDerivAt (q, p) hq1d; have hVc := hV.comp_hasFDerivAt (q, p) hq1d
  have hinv01 := (hasDerivAt_inv (mul_ne_zero hq0 hq1)).comp_hasFDerivAt (q, p) (hq0d.mul hq1d)
  have hinv02 := (hasDerivAt_inv (pow_ne_zero 2 hq0)).comp_hasFDerivAt (q, p) (hq0d.pow 2)
  have hinv03 := (hasDerivAt_inv (pow_ne_zero 3 hq0)).comp_hasFDerivAt (q, p) (hq0d.pow 3)
  have hinvF :=
    (hasDerivAt_inv (mul_ne_zero (pow_ne_zero 3 hq0) (pow_ne_zero 2 hF0))).comp_hasFDerivAt
      (q, p) ((hq0d.pow 3).mul (hFc.pow 2))
  have hcomb :=
    (((((hp0d.pow 2).mul hinv01).const_mul (ωBD / (6 * (3 + 2 * ωBD)))).add
      (((hp0d.mul hp1d).mul hinv02).const_mul (1 / (3 + 2 * ωBD)))).sub
      (((hq1d.mul (hp1d.pow 2)).mul hinv03).const_mul (1 / (3 + 2 * ωBD)))).sub
      (((hp2d.pow 2).mul hinvF).const_mul (1 / 2 : ℝ)) |>.sub ((hq0d.pow 3).mul hVc)
  refine hasFDerivAt_coprod_innerSL (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun z ↦ ?_)) fun dq dp ↦ ?_
  · rw [jordanHamiltonian_eq]
    simp only [div_eq_mul_inv, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply]
  · have hp_eq : legendreTransform ωBD F (q, v) = (q, p) :=
      legendreTransform_legendreInvTransform ωBD F hq0 hq1 hF0 hω p
    rw [legendreTransform_apply] at hp_eq
    have hp0_eq : p 0 = 6 * q 0 * q 1 * v 0 + 3 * q 0 ^ 2 * v 1 := by
      simpa [mkConfig_apply] using congrArg (fun z ↦ z.2 0) hp_eq.symm
    have hp1_eq : p 1 = 3 * q 0 ^ 2 * v 0 - ωBD / q 1 * q 0 ^ 3 * v 1 := by
      simpa [mkConfig_apply] using congrArg (fun z ↦ z.2 1) hp_eq.symm
    have hp2_eq : p 2 = -q 0 ^ 3 * F (q 1) ^ 2 * v 2 := by
      simpa [mkConfig_apply] using congrArg (fun z ↦ z.2 2) hp_eq.symm
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, coe_fst',
      coe_snd', coordProj_apply, Function.comp_apply, Pi.mul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl,
      show (3 : ℕ) - 1 = 2 from rfl, pow_one, inner_euclidean3, a, mkConfig_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, jordanPosDerivLM_apply,
      mul_zero, add_zero, zero_mul]
    rw [hp0_eq, hp1_eq, hp2_eq]
    simp only [div_eq_mul_inv, mul_pow, mul_inv]
    field_simp [hq0, hq1, hF0, hω, hω2]; ring

/-! ### 3. Symplectic Form on `positivePhaseSpace` and Poisson-Bracket Bridges -/

/-- Canonical symplectic two-form on `positivePhaseSpace` obtained by pulling back
`TauCeti.stdSymplecticForm` along `Subtype.val`. -/
def jordanSymplecticForm :
    TauCeti.SmoothTwoForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      positivePhaseSpace :=
  TauCeti.SmoothForm.mpullback
    (Subtype.val : positivePhaseSpace → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    contMDiff_subtype_val (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).constSmooth

lemma jordanSymplecticForm_def :
    jordanSymplecticForm =
      TauCeti.SmoothForm.mpullback
        (Subtype.val : positivePhaseSpace → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
        contMDiff_subtype_val
        (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).constSmooth := by rfl

/-- `jordanSymplecticForm` is a symplectic two-form on `positivePhaseSpace`. -/
theorem isSymplectic_jordanSymplecticForm : jordanSymplecticForm.IsSymplectic :=
  (TauCeti.SymplecticForm.isSymplectic_constSmooth _).mpullback_subtype_val _

/-- `jordanSymplecticForm` is fiberwise nondegenerate on `positivePhaseSpace`. -/
theorem isNondegenerate_jordanSymplecticForm : jordanSymplecticForm.IsNondegenerate :=
  isSymplectic_jordanSymplecticForm.isNondegenerate

/-- Coordinate Poisson-bracket formula on `positivePhaseSpace`:
`{f, g}(x) = ⟪∇_q f, ∇_p g⟫ - ⟪∇_p f, ∇_q g⟫`. -/
theorem jordanSymplecticForm_poissonBracket_of_hasFDerivAt
    {f g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : positivePhaseSpace} {a b c d : EuclideanSpace ℝ (Fin 3)}
    (hf : HasFDerivAt f ((innerSL ℝ a).coprod (innerSL ℝ b)) x.1)
    (hg : HasFDerivAt g ((innerSL ℝ c).coprod (innerSL ℝ d)) x.1) :
    jordanSymplecticForm.poissonBracket (f ∘ Subtype.val) (g ∘ Subtype.val) x =
      ⟪a, d⟫_ℝ - ⟪b, c⟫_ℝ := by
  rw [jordanSymplecticForm_def,
    ((TauCeti.SymplecticForm.isNondegenerate_constSmooth _).mpullback_subtype_val
      _).poissonBracket_comp
      (TauCeti.SymplecticForm.isNondegenerate_constSmooth _) contMDiff_subtype_val rfl
      (TauCeti.isRegularPoint_iff.1 (TauCeti.isRegularPoint_subtype_val x))
      hf.differentiableAt.mdifferentiableAt hg.differentiableAt.mdifferentiableAt,
    TauCeti.SymplecticForm.poissonBracket_constSmooth]
  exact TauCeti.stdSymplecticForm_poissonBracket hf hg

private lemma hasFDerivAt_neg_inner_eta
    {η : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Lη : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {q p : EuclideanSpace ℝ (Fin 3)} (hη : HasFDerivAt η Lη (0, q)) :
    let c := mkConfig (-⟪p, Lη (0, mkConfig 1 0 0)⟫_ℝ)
      (-⟪p, Lη (0, mkConfig 0 1 0)⟫_ℝ) (-⟪p, Lη (0, mkConfig 0 0 1)⟫_ℝ)
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ -⟪x.2, η (0, x.1)⟫_ℝ)
      ((innerSL ℝ c).coprod (innerSL ℝ (-η (0, q)))) (q, p) := by
  intro c
  have hq : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ (0, x.1))
      ((0 : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).prod
        (fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))) (q, p) :=
    (hasFDerivAt_const (0 : ℝ) (q, p)).prodMk
      (fst ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).hasFDerivAt
  refine hasFDerivAt_coprod_innerSL
    ((snd ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.inner ℝ
      (hη.comp (q, p) hq)).neg fun dq dp ↦ ?_
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, Function.comp_apply, zero_apply, coe_fst', coe_snd', inner_neg_left,
    inner_euclidean3, c, mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [map_zero_pair Lη dq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma fderiv_eta_zero_eq_one
    {η : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hη_const : ∀ t q', η (t, q') = η (0, q')) (q v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ η (0, q) (0, v) = fderiv ℝ η (0, q) (1, v) := by
  by_cases hd : DifferentiableAt ℝ η (0, q)
  · have hconst : (fun t : ℝ ↦ η (t, q)) = fun _ ↦ η (0, q) := funext fun t ↦ hη_const t q
    have ht : HasDerivAt (fun t : ℝ ↦ η (t, q)) (fderiv ℝ η (0, q) (1, 0)) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q))
    have h0 : fderiv ℝ η (0, q) (1, 0) = 0 := by
      rw [hconst] at ht; exact (hasDerivAt_const (0 : ℝ) (η (0, q))).unique ht |>.symm
    rw [show ((1 : ℝ), v) = (1, 0) + (0, v) from by ext <;> simp, map_add, h0, zero_add]
  · simp [fderiv_zero_of_not_differentiableAt hd]

private lemma hasDerivAt_powerCoupling (F₀ κ x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (powerCoupling F₀ κ) (F₀ * κ * x ^ (κ - 1)) x := by
  refine (((Real.hasDerivAt_rpow_const (p := κ) (Or.inl hx)).const_mul F₀).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ powerCoupling_apply F₀ κ y)).congr_deriv (by ring)

private lemma hasDerivAt_powerPotential (V₀ lam x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (powerPotential V₀ lam) (V₀ * lam * x ^ (lam - 1)) x := by
  refine (((Real.hasDerivAt_rpow_const (p := lam) (Or.inl hx)).const_mul V₀).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ powerPotential_apply V₀ lam y)).congr_deriv (by ring)

private lemma poissonBracket_jordanPower_of_isNoetherSymmetry
    (ωBD F₀ V₀ κ lam : ℝ) (hF₀ : F₀ ≠ 0) (hω : 3 + 2 * ωBD ≠ 0)
    {η : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {I : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hI : ∀ x, I x = -⟪x.2, η (0, x.1)⟫_ℝ) (hη_const : ∀ t q', η (t, q') = η (0, q'))
    (hη_diff : ∀ q ∈ positiveConfigDomain, DifferentiableAt ℝ η (0, q))
    (hsym : ∀ q ∈ positiveConfigDomain, ∀ v,
      isNoetherSymmetry (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam) 0 η 0 0 (q, v))
    (x : positivePhaseSpace) :
    jordanSymplecticForm.poissonBracket
      ((jordanHamiltonian ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam)) ∘ Subtype.val)
      (I ∘ Subtype.val) x = 0 := by
  rcases x with ⟨⟨q, p⟩, hq⟩
  obtain ⟨hq0, hq1⟩ := (mem_positivePhaseSpace_iff (q, p)).mp hq
  have hq_pos : q ∈ positiveConfigDomain := (mem_positiveConfigDomain_iff q).mpr ⟨hq0, hq1⟩
  have hF0' : powerCoupling F₀ κ (q 1) ≠ 0 := by
    rw [powerCoupling_apply]; exact mul_ne_zero hF₀ (Real.rpow_pos_of_pos hq1 κ).ne'
  have hH := hasFDerivAt_jordanHamiltonian ωBD hq0.ne' hq1.ne' hF0' hω
    (hasDerivAt_powerCoupling F₀ κ (q 1) hq1.ne')
    (hasDerivAt_powerPotential V₀ lam (q 1) hq1.ne') (p := p)
  dsimp only at hH
  set v := (legendreInvTransform ωBD (powerCoupling F₀ κ) (q, p)).2
  rw [show I = fun z ↦ -⟪z.2, η (0, z.1)⟫_ℝ from funext hI]
  have hIf := hasFDerivAt_neg_inner_eta (p := p) (hη_diff q hq_pos).hasFDerivAt
  dsimp only at hIf
  rw [jordanSymplecticForm_poissonBracket_of_hasFDerivAt hH hIf]
  have hp_snd : p = (legendreTransform ωBD (powerCoupling F₀ κ) (q, v)).2 :=
    congrArg Prod.snd (legendreTransform_legendreInvTransform ωBD (powerCoupling F₀ κ)
      hq0.ne' hq1.ne' hF0' hω p).symm
  have hterm1 :
      ⟪mkConfig
        (-(jordanPosDerivLM ωBD (powerCoupling F₀ κ (q 1)) (F₀ * κ * q 1 ^ (κ - 1))
          (powerPotential V₀ lam (q 1)) (V₀ * lam * q 1 ^ (lam - 1)) q v (mkConfig 1 0 0)))
        (-(jordanPosDerivLM ωBD (powerCoupling F₀ κ (q 1)) (F₀ * κ * q 1 ^ (κ - 1))
          (powerPotential V₀ lam (q 1)) (V₀ * lam * q 1 ^ (lam - 1)) q v (mkConfig 0 1 0))) 0,
        -η (0, q)⟫_ℝ =
      jordanPosDerivLM ωBD (F₀ * q 1 ^ κ) (F₀ * κ * q 1 ^ (κ - 1))
        (V₀ * q 1 ^ lam) (V₀ * lam * q 1 ^ (lam - 1)) q v (η (0, q)) := by
    rw [inner_neg_right, inner_euclidean3]
    simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      powerCoupling_apply, powerPotential_apply, jordanPosDerivLM_apply,
      mul_zero, add_zero, zero_mul, neg_mul]
    ring
  have hterm2 :
      ⟪v, mkConfig
        (-⟪p, fderiv ℝ η (0, q) (0, mkConfig 1 0 0)⟫_ℝ)
        (-⟪p, fderiv ℝ η (0, q) (0, mkConfig 0 1 0)⟫_ℝ)
        (-⟪p, fderiv ℝ η (0, q) (0, mkConfig 0 0 1)⟫_ℝ)⟫_ℝ =
      -jordanVelDerivLM ωBD (powerCoupling F₀ κ) q v (fderiv ℝ η (0, q) (1, v)) := by
    rw [← fderiv_eta_zero_eq_one hη_const q v, map_zero_pair (fderiv ℝ η (0, q)) v,
      ← inner_legendreTransform_eq_jordanVelDerivLM, ← hp_snd,
      inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_euclidean3]
    simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hterm1, hterm2]
  have hvar := timeDepLagrangianVariation_jordanPower_zero_ξ ωBD F₀ V₀ κ lam 0 hq_pos v η
  have hsym_q := hsym q hq_pos v
  rw [isNoetherSymmetry_def] at hsym_q
  simp at hsym_q
  linarith

/-! ### 4. Phase-Space Observables, Legendre Matching, Smoothness, and Involution -/

private lemma noetherIntegral_jordanPower_zero_ξ_eq_neg_inner
    (ωBD F₀ V₀ κ lam t : ℝ)
    {η : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {I : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hI : ∀ x, I x = -⟪x.2, η (0, x.1)⟫_ℝ) (hη_const : ∀ s q', η (s, q') = η (0, q'))
    (q v : EuclideanSpace ℝ (Fin 3)) :
    I (legendreTransform ωBD (powerCoupling F₀ κ) (q, v)) =
      noetherIntegral (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam) 0 η 0 t (q, v) := by
  rw [hI, show (legendreTransform ωBD (powerCoupling F₀ κ) (q, v)).1 = q from rfl,
    inner_legendreTransform_eq_jordanVelDerivLM, noetherIntegral_apply]
  have hfun : (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam (q, u)) =
      fun u ↦ jordanLagrangian ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) (q, u) :=
    funext fun u ↦ jordanPowerLagrangian_def ωBD F₀ V₀ κ lam (q, u)
  rw [hfun, fderiv_jordanLagrangian_vel, hη_const t q]
  simp

private lemma hasFDerivAt_phaseIX2_raw (q p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ -z.2 2)
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3))).coprod (innerSL ℝ (mkConfig 0 0 (-1))))
      (q, p) := by
  refine hasFDerivAt_coprod_innerSL (hasFDerivAt_pCoord 2 (q, p)).neg fun dq dp ↦ ?_
  simp [inner_euclidean3, mkConfig_apply]

private lemma fin3_poissonBracket_zero_of_upper {F : positivePhaseSpace → Fin 3 → ℝ}
    (h01 : ∀ x, jordanSymplecticForm.poissonBracket (F · 0) (F · 1) x = 0)
    (h02 : ∀ x, jordanSymplecticForm.poissonBracket (F · 0) (F · 2) x = 0)
    (h12 : ∀ x, jordanSymplecticForm.poissonBracket (F · 1) (F · 2) x = 0)
    (i j : Fin 3) (x : positivePhaseSpace) :
    jordanSymplecticForm.poissonBracket (F · i) (F · j) x = 0 := by
  fin_cases i <;> fin_cases j
  · exact TauCeti.SmoothTwoForm.poissonBracket_self _ _ _
  · exact h01 x
  · exact h02 x
  · rw [← TauCeti.SmoothTwoForm.neg_poissonBracket]; exact neg_eq_zero.mpr (h01 x)
  · exact TauCeti.SmoothTwoForm.poissonBracket_self _ _ _
  · exact h12 x
  · rw [← TauCeti.SmoothTwoForm.neg_poissonBracket]; exact neg_eq_zero.mpr (h02 x)
  · rw [← TauCeti.SmoothTwoForm.neg_poissonBracket]; exact neg_eq_zero.mpr (h12 x)
  · exact TauCeti.SmoothTwoForm.poissonBracket_self _ _ _

/-- Model A canonical Hamiltonian `(κ, λ) = (1/2, 1)` on `ℝ³ × ℝ³`. -/
def modelAHam (ωBD F₀ V₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  jordanHamiltonian ωBD (powerCoupling F₀ (1 / 2)) (powerPotential V₀ 1) x

lemma modelAHam_def (ωBD F₀ V₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    modelAHam ωBD F₀ V₀ x =
      jordanHamiltonian ωBD (powerCoupling F₀ (1 / 2)) (powerPotential V₀ 1) x := by rfl

/-- Restriction of `modelAHam` to `positivePhaseSpace`. -/
def modelAHamOnU (ωBD F₀ V₀ : ℝ) (x : positivePhaseSpace) : ℝ := modelAHam ωBD F₀ V₀ x.1

lemma modelAHamOnU_apply (ωBD F₀ V₀ : ℝ) (x : positivePhaseSpace) :
    modelAHamOnU ωBD F₀ V₀ x = modelAHam ωBD F₀ V₀ x.1 := by rfl

/-- Phase-space Noether integral `I(X_2) = -p_ψ` corresponding to `X_2 = ∂_ψ`. -/
def phaseIX2 (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ := -x.2 2

@[simp]
lemma phaseIX2_apply (q p : EuclideanSpace ℝ (Fin 3)) : phaseIX2 (q, p) = -p 2 := by rfl

/-- Restriction of `phaseIX2` to `positivePhaseSpace`. -/
def phaseIX2OnU (x : positivePhaseSpace) : ℝ := phaseIX2 x.1

lemma phaseIX2OnU_apply (x : positivePhaseSpace) : phaseIX2OnU x = phaseIX2 x.1 := by rfl

/-- Phase-space Noether integral `I(X_3) = -(a p_a - 3 φ p_φ)` corresponding to
`X_3 = a ∂_a - 3 φ ∂_φ`. -/
def phaseIX3 (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(x.1 0 * x.2 0 - 3 * x.1 1 * x.2 1)

@[simp]
lemma phaseIX3_apply (q p : EuclideanSpace ℝ (Fin 3)) :
    phaseIX3 (q, p) = -(q 0 * p 0 - 3 * q 1 * p 1) := by rfl

/-- Restriction of `phaseIX3` to `positivePhaseSpace`. -/
def phaseIX3OnU (x : positivePhaseSpace) : ℝ := phaseIX3 x.1

lemma phaseIX3OnU_apply (x : positivePhaseSpace) : phaseIX3OnU x = phaseIX3 x.1 := by rfl

/-- Phase-space Noether integral `I(X_4)` corresponding to `symX4Repaired_q` (`(1/2, 1)`). -/
def phaseIX4 (ωBD F₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(-(x.1 0 / 3 * x.1 2) * x.2 0 + x.1 1 * x.1 2 * x.2 1 +
    1 / F₀ ^ 2 * Real.log (x.1 0 / x.1 1 ^ (1 + ωBD)) * x.2 2)

@[simp]
lemma phaseIX4_apply (ωBD F₀ : ℝ) (q p : EuclideanSpace ℝ (Fin 3)) :
    phaseIX4 ωBD F₀ (q, p) =
      -(-(q 0 / 3 * q 2) * p 0 + q 1 * q 2 * p 1 +
        1 / F₀ ^ 2 * Real.log (q 0 / q 1 ^ (1 + ωBD)) * p 2) := by rfl

/-- Restriction of `phaseIX4` to `positivePhaseSpace`. -/
def phaseIX4OnU (ωBD F₀ : ℝ) (x : positivePhaseSpace) : ℝ := phaseIX4 ωBD F₀ x.1

lemma phaseIX4OnU_apply (ωBD F₀ : ℝ) (x : positivePhaseSpace) :
    phaseIX4OnU ωBD F₀ x = phaseIX4 ωBD F₀ x.1 := by rfl

/-- Model B canonical Hamiltonian `(κ, λ) = (modelBKappa ωBD, modelBLam ωBD)` on `ℝ³ × ℝ³`. -/
def modelBHam (ωBD F₀ V₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  jordanHamiltonian ωBD (powerCoupling F₀ (modelBKappa ωBD))
    (powerPotential V₀ (modelBLam ωBD)) x

lemma modelBHam_def (ωBD F₀ V₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    modelBHam ωBD F₀ V₀ x =
      jordanHamiltonian ωBD (powerCoupling F₀ (modelBKappa ωBD))
        (powerPotential V₀ (modelBLam ωBD)) x := by rfl

/-- Restriction of `modelBHam` to `positivePhaseSpace`. -/
def modelBHamOnU (ωBD F₀ V₀ : ℝ) (x : positivePhaseSpace) : ℝ := modelBHam ωBD F₀ V₀ x.1

lemma modelBHamOnU_apply (ωBD F₀ V₀ : ℝ) (x : positivePhaseSpace) :
    modelBHamOnU ωBD F₀ V₀ x = modelBHam ωBD F₀ V₀ x.1 := by rfl

/-- Phase-space Noether integral `I(\bar{X}_3)` corresponding to `symX3BarRepaired_q`. -/
def phaseIX3Bar (ωBD : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(x.1 1 ^ beta1 ωBD * x.1 0 ^ beta2 ωBD) *
    (x.2 0 - 6 / (3 + modelBSq ωBD) * (x.1 1 / x.1 0) * x.2 1)

lemma phaseIX3Bar_apply (ωBD : ℝ) (q p : EuclideanSpace ℝ (Fin 3)) :
    phaseIX3Bar ωBD (q, p) =
      -(q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD) *
        (p 0 - 6 / (3 + modelBSq ωBD) * (q 1 / q 0) * p 1) := by rfl

/-- Restriction of `phaseIX3Bar` to `positivePhaseSpace`. -/
def phaseIX3BarOnU (ωBD : ℝ) (x : positivePhaseSpace) : ℝ := phaseIX3Bar ωBD x.1

lemma phaseIX3BarOnU_apply (ωBD : ℝ) (x : positivePhaseSpace) :
    phaseIX3BarOnU ωBD x = phaseIX3Bar ωBD x.1 := by rfl

/-- Phase-space Noether integral `I(\bar{X}_4)` corresponding to `symX4BarRepaired_q`. -/
def phaseIX4Bar (ωBD F₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(x.1 1 ^ beta1 ωBD * x.1 0 ^ beta2 ωBD) *
    (-(x.1 2 * x.2 0) +
      6 / (3 + modelBSq ωBD) * x.1 2 * (x.1 1 / x.1 0) * x.2 1 +
      24 * (ωBD + 3 / 2) /
        (F₀ ^ 2 * (modelBSq ωBD + 1) * (3 + modelBSq ωBD) * x.1 0) *
        x.1 1 ^ (-(1 + modelBSq ωBD) / 2) * x.2 2)

lemma phaseIX4Bar_apply (ωBD F₀ : ℝ) (q p : EuclideanSpace ℝ (Fin 3)) :
    phaseIX4Bar ωBD F₀ (q, p) =
      -(q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD) *
        (-(q 2 * p 0) +
          6 / (3 + modelBSq ωBD) * q 2 * (q 1 / q 0) * p 1 +
          24 * (ωBD + 3 / 2) /
            (F₀ ^ 2 * (modelBSq ωBD + 1) * (3 + modelBSq ωBD) * q 0) *
            q 1 ^ (-(1 + modelBSq ωBD) / 2) * p 2) := by rfl

/-- Restriction of `phaseIX4Bar` to `positivePhaseSpace`. -/
def phaseIX4BarOnU (ωBD F₀ : ℝ) (x : positivePhaseSpace) : ℝ := phaseIX4Bar ωBD F₀ x.1

lemma phaseIX4BarOnU_apply (ωBD F₀ : ℝ) (x : positivePhaseSpace) :
    phaseIX4BarOnU ωBD F₀ x = phaseIX4Bar ωBD F₀ x.1 := by rfl

private lemma phaseIX2_eq_neg_inner
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    phaseIX2 x = -⟪x.2, symX2_q (0, x.1)⟫_ℝ := by
  rw [phaseIX2, symX2_q_apply, inner_euclidean3]; simp [mkConfig_apply]

private lemma phaseIX3_eq_neg_inner
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    phaseIX3 x = -⟪x.2, symX3_q (0, x.1)⟫_ℝ := by
  rw [phaseIX3, symX3_q_apply, inner_euclidean3]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma phaseIX4_eq_neg_inner (ωBD F₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    phaseIX4 ωBD F₀ x = -⟪x.2, symX4Repaired_q ωBD F₀ (0, x.1)⟫_ℝ := by
  rw [phaseIX4, symX4Repaired_q_apply, inner_euclidean3]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma phaseIX3Bar_eq_neg_inner (ωBD : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    phaseIX3Bar ωBD x = -⟪x.2, symX3BarRepaired_q ωBD (0, x.1)⟫_ℝ := by
  rw [phaseIX3Bar, symX3BarRepaired_q_apply, inner_euclidean3, modelBSq_def]
  simp only [PiLp.smul_apply, smul_eq_mul, mkConfig_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma phaseIX4Bar_eq_neg_inner (ωBD F₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    phaseIX4Bar ωBD F₀ x = -⟪x.2, symX4BarRepaired_q ωBD F₀ (0, x.1)⟫_ℝ := by
  rw [phaseIX4Bar, symX4BarRepaired_q_apply, inner_euclidean3, modelBSq_def]
  simp only [PiLp.smul_apply, smul_eq_mul, mkConfig_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma jordanPowerHam_legendreTransform (ωBD F₀ V₀ κ lam t : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0)
    (hω : 3 + 2 * ωBD ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    jordanHamiltonian ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam)
        (legendreTransform ωBD (powerCoupling F₀ κ) (q, v)) =
      noetherIntegral (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam)
        symX1_t symX1_q (fun _ ↦ 0) t (q, v) := by
  have hL : (fun _ : ℝ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam) =
      fun _ ↦ jordanLagrangian ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) :=
    funext fun _ ↦ funext fun z ↦ jordanPowerLagrangian_def _ _ _ _ _ z
  rw [jordanHamiltonian_legendreTransform _ _ _ hq0 hq1 hω, hL,
    funext symX1_t_apply, funext symX1_q_apply, noetherIntegral_jordan_X1]

/-- `modelAHam` equals `I(X_1)` along the Model A Legendre transform. -/
theorem modelAHam_legendreTransform (ωBD F₀ V₀ t : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0)
    (hω : 3 + 2 * ωBD ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    modelAHam ωBD F₀ V₀ (legendreTransform ωBD (powerCoupling F₀ (1 / 2)) (q, v)) =
      noetherIntegral (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (1 / 2) 1)
        symX1_t symX1_q (fun _ ↦ 0) t (q, v) :=
  jordanPowerHam_legendreTransform ωBD F₀ V₀ (1 / 2) 1 t hq0 hq1 hω v

/-- `phaseIX2` equals `I(X_2)` along the Legendre transform for arbitrary `(κ, λ)`. -/
theorem phaseIX2_legendreTransform (ωBD F₀ V₀ κ lam t : ℝ)
    (q v : EuclideanSpace ℝ (Fin 3)) :
    phaseIX2 (legendreTransform ωBD (powerCoupling F₀ κ) (q, v)) =
      noetherIntegral (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ κ lam)
        0 symX2_q 0 t (q, v) :=
  noetherIntegral_jordanPower_zero_ξ_eq_neg_inner ωBD F₀ V₀ κ lam t
    phaseIX2_eq_neg_inner (fun _ _ ↦ by simp [symX2_q_apply]) q v

/-- `phaseIX3` equals `I(X_3)` along the Model A Legendre transform. -/
theorem phaseIX3_legendreTransform (ωBD F₀ V₀ t : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    phaseIX3 (legendreTransform ωBD (powerCoupling F₀ (1 / 2)) (q, v)) =
      noetherIntegral (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (1 / 2) 1)
        0 symX3_q 0 t (q, v) :=
  noetherIntegral_jordanPower_zero_ξ_eq_neg_inner ωBD F₀ V₀ (1 / 2) 1 t
    phaseIX3_eq_neg_inner (fun _ _ ↦ by simp [symX3_q_apply]) q v

/-- `phaseIX4` equals `I(X_4)` (repaired) along the Model A Legendre transform. -/
theorem phaseIX4_legendreTransform (ωBD F₀ V₀ t : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    phaseIX4 ωBD F₀ (legendreTransform ωBD (powerCoupling F₀ (1 / 2)) (q, v)) =
      noetherIntegral (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (1 / 2) 1)
        0 (symX4Repaired_q ωBD F₀) 0 t (q, v) :=
  noetherIntegral_jordanPower_zero_ξ_eq_neg_inner ωBD F₀ V₀ (1 / 2) 1 t
    (phaseIX4_eq_neg_inner ωBD F₀) (fun _ _ ↦ by simp [symX4Repaired_q_apply]) q v

/-- `modelBHam` equals `I(X_1)` along the Model B Legendre transform. -/
theorem modelBHam_legendreTransform (ωBD F₀ V₀ t : ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0)
    (hω : 3 + 2 * ωBD ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    modelBHam ωBD F₀ V₀ (legendreTransform ωBD (powerCoupling F₀ (modelBKappa ωBD)) (q, v)) =
      noetherIntegral
        (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD))
        symX1_t symX1_q (fun _ ↦ 0) t (q, v) :=
  jordanPowerHam_legendreTransform ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD) t hq0 hq1 hω v

/-- `phaseIX3Bar` equals `I(\bar{X}_3)` (repaired) along the Model B Legendre transform. -/
theorem phaseIX3Bar_legendreTransform (ωBD F₀ V₀ t : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    phaseIX3Bar ωBD (legendreTransform ωBD (powerCoupling F₀ (modelBKappa ωBD)) (q, v)) =
      noetherIntegral
        (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD))
        0 (symX3BarRepaired_q ωBD) 0 t (q, v) :=
  noetherIntegral_jordanPower_zero_ξ_eq_neg_inner ωBD F₀ V₀ (modelBKappa ωBD)
    (modelBLam ωBD) t (phaseIX3Bar_eq_neg_inner ωBD)
    (fun _ _ ↦ by simp [symX3BarRepaired_q_apply]) q v

/-- `phaseIX4Bar` equals `I(\bar{X}_4)` (repaired) along the Model B Legendre transform. -/
theorem phaseIX4Bar_legendreTransform (ωBD F₀ V₀ t : ℝ) (q v : EuclideanSpace ℝ (Fin 3)) :
    phaseIX4Bar ωBD F₀ (legendreTransform ωBD (powerCoupling F₀ (modelBKappa ωBD)) (q, v)) =
      noetherIntegral
        (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD))
        0 (symX4BarRepaired_q ωBD F₀) 0 t (q, v) :=
  noetherIntegral_jordanPower_zero_ξ_eq_neg_inner ωBD F₀ V₀ (modelBKappa ωBD)
    (modelBLam ωBD) t (phaseIX4Bar_eq_neg_inner ωBD F₀)
    (fun _ _ ↦ by simp [symX4BarRepaired_q_apply]) q v

private lemma contMDiff_jordanPowerHam (ωBD F₀ V₀ κ lam : ℝ) (hF₀ : F₀ ≠ 0) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
      (jordanHamiltonian ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) ∘
        Subtype.val : positivePhaseSpace → ℝ) :=
  contMDiff_on_positivePhaseSpace
    (contDiffOn_jordanHamiltonian ωBD (contDiffOn_powerCoupling F₀ κ)
      (contDiffOn_powerPotential V₀ lam) fun φ hφ ↦ by
        rw [powerCoupling_apply]; exact mul_ne_zero hF₀ (Real.rpow_pos_of_pos hφ κ).ne')

/-- `modelAHamOnU` is smooth on `positivePhaseSpace` when `F₀ ≠ 0`. -/
theorem contMDiff_modelAHamOnU (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
      (modelAHamOnU ωBD F₀ V₀) :=
  contMDiff_jordanPowerHam ωBD F₀ V₀ (1 / 2) 1 hF₀

/-- `phaseIX2OnU` is smooth on `positivePhaseSpace`. -/
theorem contMDiff_phaseIX2OnU :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ phaseIX2OnU :=
  contMDiff_on_positivePhaseSpace (contDiffOn_pCoord 2).neg

/-- `phaseIX3OnU` is smooth on `positivePhaseSpace`. -/
theorem contMDiff_phaseIX3OnU :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ phaseIX3OnU :=
  contMDiff_on_positivePhaseSpace
    ((((contDiffOn_qCoord 0).mul (contDiffOn_pCoord 0)).sub
      (((contDiffOn_const (c := (3 : ℝ))).mul (contDiffOn_qCoord 1)).mul
        (contDiffOn_pCoord 1))).neg)

private lemma contDiffOn_q0_rpow (r : ℝ) : ContDiffOn ℝ ∞ (fun x ↦ x.1 0 ^ r) posPhaseSet :=
  contDiffOn_q_rpow 0 (fun x hx ↦ ((mem_posPhaseSet_iff x).mp hx).1.ne') r

private lemma contDiffOn_q1_rpow (r : ℝ) : ContDiffOn ℝ ∞ (fun x ↦ x.1 1 ^ r) posPhaseSet :=
  contDiffOn_q_rpow 1 (fun x hx ↦ ((mem_posPhaseSet_iff x).mp hx).2.ne') r

/-- `phaseIX4OnU` is smooth on `positivePhaseSpace`. -/
theorem contMDiff_phaseIX4OnU (ωBD F₀ : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
      (phaseIX4OnU ωBD F₀) := by
  refine contMDiff_on_positivePhaseSpace ?_
  have hlog : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      Real.log (x.1 0 / x.1 1 ^ (1 + ωBD))) posPhaseSet :=
    ((contDiffOn_qCoord 0).div (contDiffOn_q1_rpow (1 + ωBD)) fun x hx ↦
      (Real.rpow_pos_of_pos ((mem_posPhaseSet_iff x).mp hx).2 _).ne').log fun x hx ↦
      div_ne_zero ((mem_posPhaseSet_iff x).mp hx).1.ne'
        (Real.rpow_pos_of_pos ((mem_posPhaseSet_iff x).mp hx).2 _).ne'
  exact ((((((contDiffOn_qCoord 0).div_const 3).mul (contDiffOn_qCoord 2)).neg.mul
      (contDiffOn_pCoord 0)).add
    (((contDiffOn_qCoord 1).mul (contDiffOn_qCoord 2)).mul (contDiffOn_pCoord 1))).add
    (((contDiffOn_const (c := 1 / F₀ ^ 2)).mul hlog).mul (contDiffOn_pCoord 2))).neg

/-- `modelBHamOnU` is smooth on `positivePhaseSpace` when `F₀ ≠ 0`. -/
theorem contMDiff_modelBHamOnU (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
      (modelBHamOnU ωBD F₀ V₀) :=
  contMDiff_jordanPowerHam ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD) hF₀

/-- `phaseIX3BarOnU` is smooth on `positivePhaseSpace`. -/
theorem contMDiff_phaseIX3BarOnU (ωBD : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
      (phaseIX3BarOnU ωBD) := by
  refine contMDiff_on_positivePhaseSpace ?_
  have hpref := ((contDiffOn_q1_rpow (beta1 ωBD)).mul (contDiffOn_q0_rpow (beta2 ωBD))).neg
  have hlin := (contDiffOn_pCoord 0).sub
    ((((contDiffOn_const (c := 6 / (3 + modelBSq ωBD))).mul
      ((contDiffOn_qCoord 1).div (contDiffOn_qCoord 0)
        fun x hx ↦ ((mem_posPhaseSet_iff x).mp hx).1.ne')).mul (contDiffOn_pCoord 1)))
  exact hpref.mul hlin

/-- `phaseIX4BarOnU` is smooth on `positivePhaseSpace`. -/
theorem contMDiff_phaseIX4BarOnU (ωBD F₀ : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞
      (phaseIX4BarOnU ωBD F₀) := by
  refine contMDiff_on_positivePhaseSpace ?_
  have hpref := ((contDiffOn_q1_rpow (beta1 ωBD)).mul (contDiffOn_q0_rpow (beta2 ωBD))).neg
  have ht1 := ((contDiffOn_qCoord 2).mul (contDiffOn_pCoord 0)).neg
  have ht2 := (((contDiffOn_const (c := 6 / (3 + modelBSq ωBD))).mul (contDiffOn_qCoord 2)).mul
    ((contDiffOn_qCoord 1).div (contDiffOn_qCoord 0)
      fun x hx ↦ ((mem_posPhaseSet_iff x).mp hx).1.ne')).mul (contDiffOn_pCoord 1)
  have ht3 : ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      24 * (ωBD + 3 / 2) / (F₀ ^ 2 * (modelBSq ωBD + 1) * (3 + modelBSq ωBD) * x.1 0) *
        x.1 1 ^ (-(1 + modelBSq ωBD) / 2) * x.2 2) posPhaseSet := by
    by_cases h0 : F₀ ^ 2 * (modelBSq ωBD + 1) * (3 + modelBSq ωBD) = 0
    · simp only [h0, zero_mul, div_zero]; exact contDiffOn_const
    · exact ((contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_qCoord 0)) fun x hx ↦
        mul_ne_zero h0 ((mem_posPhaseSet_iff x).mp hx).1.ne').mul
        (contDiffOn_q1_rpow _)).mul (contDiffOn_pCoord 2)
  exact hpref.mul ((ht1.add ht2).add ht3)

private lemma poissonBracket_phaseIX2_neg_inner
    {η : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {IOnU : positivePhaseSpace → ℝ}
    (hI : ∀ y : positivePhaseSpace, IOnU y = -⟪y.1.2, η (0, y.1.1)⟫_ℝ)
    (hη_const : ∀ t q', η (t, q') = η (0, q'))
    {x : positivePhaseSpace} (hη_diff : DifferentiableAt ℝ η (0, x.1.1)) :
    jordanSymplecticForm.poissonBracket phaseIX2OnU IOnU x =
      -⟪x.1.2, fderiv ℝ η (0, x.1.1) (1, mkConfig 0 0 1)⟫_ℝ := by
  have h2 : phaseIX2OnU =
      (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ -z.2 2) ∘ Subtype.val := rfl
  have h1 : IOnU = (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      -⟪z.2, η (0, z.1)⟫_ℝ) ∘ Subtype.val := funext hI
  rw [h2, h1]
  have hIf := hasFDerivAt_neg_inner_eta (p := x.1.2) hη_diff.hasFDerivAt
  dsimp only at hIf
  rw [jordanSymplecticForm_poissonBracket_of_hasFDerivAt (hasFDerivAt_phaseIX2_raw x.1.1 x.1.2) hIf,
    ← fderiv_eta_zero_eq_one hη_const x.1.1 (mkConfig 0 0 1), inner_zero_left, zero_sub,
    inner_euclidean3]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_mul, zero_add]
  ring

/-- Model A involution `{H_A, I_2} = 0` on `positivePhaseSpace`. -/
theorem poissonBracket_modelAHam_phaseIX2 (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0)
    (hω : 3 + 2 * ωBD ≠ 0) (x : positivePhaseSpace) :
    jordanSymplecticForm.poissonBracket (modelAHamOnU ωBD F₀ V₀) phaseIX2OnU x = 0 :=
  poissonBracket_jordanPower_of_isNoetherSymmetry ωBD F₀ V₀ (1 / 2) 1 hF₀ hω
    phaseIX2_eq_neg_inner (fun _ _ ↦ by simp [symX2_q_apply])
    (fun q _ ↦ differentiableAt_symX2_q (0, q))
    (fun _ hq v ↦ isNoetherSymmetry_X2 ωBD F₀ V₀ (1 / 2) 1 0 hq v) x

/-- Model A involution `{H_A, I_3} = 0` on `positivePhaseSpace`. -/
theorem poissonBracket_modelAHam_phaseIX3 (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0)
    (hω : 3 + 2 * ωBD ≠ 0) (x : positivePhaseSpace) :
    jordanSymplecticForm.poissonBracket (modelAHamOnU ωBD F₀ V₀) phaseIX3OnU x = 0 :=
  poissonBracket_jordanPower_of_isNoetherSymmetry ωBD F₀ V₀ (1 / 2) 1 hF₀ hω
    phaseIX3_eq_neg_inner (fun _ _ ↦ by simp [symX3_q_apply])
    (fun q _ ↦ differentiableAt_symX3_q (0, q))
    (fun _ hq v ↦ isNoetherSymmetry_X3 ωBD F₀ V₀ 0 hq v) x

/-- Model A involution `{I_2, I_3} = 0` on `positivePhaseSpace`. -/
theorem poissonBracket_phaseIX2_phaseIX3 (x : positivePhaseSpace) :
    jordanSymplecticForm.poissonBracket phaseIX2OnU phaseIX3OnU x = 0 := by
  rw [poissonBracket_phaseIX2_neg_inner (IOnU := phaseIX3OnU)
      (fun y ↦ phaseIX3_eq_neg_inner y.1)
      (fun _ _ ↦ by simp [symX3_q_apply]) (differentiableAt_symX3_q (0, x.1.1)),
    fderiv_symX3_q_apply]
  simp [inner_euclidean3, mkConfig_apply]

/-- Model A conservation `{H_A, I_4} = 0` on `positivePhaseSpace`. -/
theorem poissonBracket_modelAHam_phaseIX4 (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0)
    (hω : 3 + 2 * ωBD ≠ 0) (x : positivePhaseSpace) :
    jordanSymplecticForm.poissonBracket (modelAHamOnU ωBD F₀ V₀) (phaseIX4OnU ωBD F₀) x = 0 :=
  poissonBracket_jordanPower_of_isNoetherSymmetry ωBD F₀ V₀ (1 / 2) 1 hF₀ hω
    (phaseIX4_eq_neg_inner ωBD F₀) (fun _ _ ↦ by simp [symX4Repaired_q_apply])
    (fun _ hq ↦ differentiableAt_symX4Repaired_q ωBD F₀ hq)
    (fun _ hq v ↦ isNoetherSymmetry_X4Repaired ωBD F₀ V₀ 0 hF₀ hq v) x

/-- Model A non-involution bracket `{I_2, I_4} = -(1/3) I_3` on `positivePhaseSpace`. -/
theorem poissonBracket_phaseIX2_phaseIX4 (ωBD F₀ : ℝ) (x : positivePhaseSpace) :
    jordanSymplecticForm.poissonBracket phaseIX2OnU (phaseIX4OnU ωBD F₀) x =
      -(1 / 3 : ℝ) * phaseIX3 x.1 := by
  have hq : x.1.1 ∈ positiveConfigDomain :=
    (mem_positiveConfigDomain_iff x.1.1).mpr ((mem_positivePhaseSpace_iff x.1).mp x.2)
  rw [poissonBracket_phaseIX2_neg_inner (IOnU := phaseIX4OnU ωBD F₀)
      (fun y ↦ phaseIX4_eq_neg_inner ωBD F₀ y.1)
      (fun _ _ ↦ by simp [symX4Repaired_q_apply]) (differentiableAt_symX4Repaired_q ωBD F₀ hq),
    fderiv_symX4Repaired_q_apply ωBD F₀ hq, inner_euclidean3, phaseIX3]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Model B involution `{H_B, I_2} = 0` on `positivePhaseSpace`. -/
theorem poissonBracket_modelBHam_phaseIX2 (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0)
    (hω : 0 < 3 + 2 * ωBD) (x : positivePhaseSpace) :
    jordanSymplecticForm.poissonBracket (modelBHamOnU ωBD F₀ V₀) phaseIX2OnU x = 0 :=
  poissonBracket_jordanPower_of_isNoetherSymmetry ωBD F₀ V₀ (modelBKappa ωBD)
    (modelBLam ωBD) hF₀ hω.ne' phaseIX2_eq_neg_inner (fun _ _ ↦ by simp [symX2_q_apply])
    (fun q _ ↦ differentiableAt_symX2_q (0, q))
    (fun _ hq v ↦ isNoetherSymmetry_X2 ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD) 0 hq v) x

/-- Model B involution `{H_B, \bar{I}_3} = 0` on `positivePhaseSpace`. -/
theorem poissonBracket_modelBHam_phaseIX3Bar (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0)
    (hω : 0 < 3 + 2 * ωBD) (x : positivePhaseSpace) :
    jordanSymplecticForm.poissonBracket (modelBHamOnU ωBD F₀ V₀) (phaseIX3BarOnU ωBD) x = 0 :=
  poissonBracket_jordanPower_of_isNoetherSymmetry ωBD F₀ V₀ (modelBKappa ωBD)
    (modelBLam ωBD) hF₀ hω.ne' (phaseIX3Bar_eq_neg_inner ωBD)
    (fun _ _ ↦ by simp [symX3BarRepaired_q_apply])
    (fun _ hq ↦ differentiableAt_symX3BarRepaired_q ωBD hq)
    (fun _ hq v ↦ isNoetherSymmetry_X3BarRepaired ωBD F₀ V₀ 0 hω hq v) x

/-- Model B involution `{I_2, \bar{I}_3} = 0` on `positivePhaseSpace`. -/
theorem poissonBracket_phaseIX2_phaseIX3Bar (ωBD : ℝ) (x : positivePhaseSpace) :
    jordanSymplecticForm.poissonBracket phaseIX2OnU (phaseIX3BarOnU ωBD) x = 0 := by
  have hq : x.1.1 ∈ positiveConfigDomain :=
    (mem_positiveConfigDomain_iff x.1.1).mpr ((mem_positivePhaseSpace_iff x.1).mp x.2)
  rw [poissonBracket_phaseIX2_neg_inner (IOnU := phaseIX3BarOnU ωBD)
      (fun y ↦ phaseIX3Bar_eq_neg_inner ωBD y.1)
      (fun _ _ ↦ by simp [symX3BarRepaired_q_apply])
      (differentiableAt_symX3BarRepaired_q ωBD hq),
    fderiv_symX3BarRepaired_q_apply ωBD hq, inner_euclidean3]
  simp [mkConfig_apply]

/-- Model B conservation `{H_B, \bar{I}_4} = 0` on `positivePhaseSpace`. -/
theorem poissonBracket_modelBHam_phaseIX4Bar (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0)
    (hω : 0 < 3 + 2 * ωBD) (x : positivePhaseSpace) :
    jordanSymplecticForm.poissonBracket
      (modelBHamOnU ωBD F₀ V₀) (phaseIX4BarOnU ωBD F₀) x = 0 :=
  poissonBracket_jordanPower_of_isNoetherSymmetry ωBD F₀ V₀ (modelBKappa ωBD)
    (modelBLam ωBD) hF₀ hω.ne' (phaseIX4Bar_eq_neg_inner ωBD F₀)
    (fun _ _ ↦ by simp [symX4BarRepaired_q_apply])
    (fun _ hq ↦ differentiableAt_symX4BarRepaired_q ωBD F₀ hq)
    (fun _ hq v ↦ isNoetherSymmetry_X4BarRepaired ωBD F₀ V₀ 0 hω hF₀ hq v) x

/-- Model B non-involution bracket `{I_2, \bar{I}_4} = -\bar{I}_3` on `positivePhaseSpace`. -/
theorem poissonBracket_phaseIX2_phaseIX4Bar (ωBD F₀ : ℝ) (x : positivePhaseSpace) :
    jordanSymplecticForm.poissonBracket phaseIX2OnU (phaseIX4BarOnU ωBD F₀) x =
      -phaseIX3Bar ωBD x.1 := by
  have hq : x.1.1 ∈ positiveConfigDomain :=
    (mem_positiveConfigDomain_iff x.1.1).mpr ((mem_positivePhaseSpace_iff x.1).mp x.2)
  rw [poissonBracket_phaseIX2_neg_inner (IOnU := phaseIX4BarOnU ωBD F₀)
      (fun y ↦ phaseIX4Bar_eq_neg_inner ωBD F₀ y.1)
      (fun _ _ ↦ by simp [symX4BarRepaired_q_apply])
      (differentiableAt_symX4BarRepaired_q ωBD F₀ hq),
    fderiv_symX4BarRepaired_q_apply ωBD F₀ hq, inner_euclidean3, phaseIX3Bar, modelBSq_def]
  dsimp only
  simp only [PiLp.smul_apply, smul_eq_mul, mkConfig_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

/-! ### 5. Regularity, Liouville Integrability, and Superintegrability -/

private lemma dense_linear_p1_ne_zero (α β : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hβ : ∀ q ∈ positiveConfigDomain, β q ≠ 0) :
    Dense {x : positivePhaseSpace | α x.1.1 * x.1.2 0 + β x.1.1 * x.1.2 1 ≠ 0} := by
  rintro ⟨⟨q, p⟩, hq⟩
  rcases ne_or_eq (α q * p 0 + β q * p 1) 0 with h | h
  · exact subset_closure h
  have hq_pos : q ∈ positiveConfigDomain :=
    (mem_positiveConfigDomain_iff q).mpr ((mem_positivePhaseSpace_iff (q, p)).mp hq)
  let g (ε : ℝ) : positivePhaseSpace :=
    ⟨(q, p + ε • mkConfig 0 1 0),
      (mem_positivePhaseSpace_iff _).mpr ((mem_positivePhaseSpace_iff (q, p)).mp hq)⟩
  have hg : Tendsto g (𝓝[≠] 0) (𝓝 ⟨(q, p), hq⟩) := by
    have hc : Continuous g :=
      (continuous_const.prodMk
        (continuous_const.add (continuous_id.smul continuous_const))).subtype_mk _
    simpa [g] using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
  refine mem_closure_of_tendsto hg ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change α q * (p + ε • mkConfig 0 1 0) 0 + β q * (p + ε • mkConfig 0 1 0) 1 ≠ 0
  have hlin : α q * (p + ε • mkConfig 0 1 0) 0 + β q * (p + ε • mkConfig 0 1 0) 1 =
      (α q * p 0 + β q * p 1) + ε * β q := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkConfig_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hlin, h, zero_add]
  exact mul_ne_zero hε (hβ q hq_pos)

private lemma isRegularPoint_vertical_block
    {f₀ f₁ f₂ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    {a₀ a₂ b₀ : EuclideanSpace ℝ (Fin 3)} {c₀ c₁ : ℝ}
    (hf₀ : HasFDerivAt f₀ ((innerSL ℝ a₀).coprod (innerSL ℝ b₀)) x)
    (hf₁ : HasFDerivAt f₁
      ((innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3))).coprod (innerSL ℝ (mkConfig 0 0 (-1)))) x)
    (hf₂ : HasFDerivAt f₂ ((innerSL ℝ a₂).coprod (innerSL ℝ (mkConfig c₀ c₁ 0))) x)
    (hd : b₀ 0 * c₁ - b₀ 1 * c₀ ≠ 0) :
    TauCeti.IsRegularPoint
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, Fin 3 → ℝ) (fun z ↦ ![f₀ z, f₁ z, f₂ z]) x := by
  have hF : HasFDerivAt (fun z ↦ ![f₀ z, f₁ z, f₂ z])
      (ContinuousLinearMap.pi
        ![(innerSL ℝ a₀).coprod (innerSL ℝ b₀),
          (innerSL ℝ (0 : EuclideanSpace ℝ (Fin 3))).coprod (innerSL ℝ (mkConfig 0 0 (-1))),
          (innerSL ℝ a₂).coprod (innerSL ℝ (mkConfig c₀ c₁ 0))]) x := by
    rw [show (fun z ↦ ![f₀ z, f₁ z, f₂ z]) = fun z i ↦ (![f₀, f₁, f₂] : Fin 3 → _) i z from
      funext fun z ↦ funext fun i ↦ by fin_cases i <;> rfl]
    refine hasFDerivAt_pi.2 fun i ↦ ?_
    fin_cases i <;> assumption
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv, hF.fderiv]
  intro y
  set d := b₀ 0 * c₁ - b₀ 1 * c₀
  let w : EuclideanSpace ℝ (Fin 3) :=
    mkConfig ((c₁ * (y 0 + b₀ 2 * y 1) - b₀ 1 * y 2) / d)
      ((-c₀ * (y 0 + b₀ 2 * y 1) + b₀ 0 * y 2) / d) (-y 1)
  refine ⟨(0, w), funext fun i ↦ ?_⟩
  fin_cases i
  · simp [ContinuousLinearMap.pi_apply, inner_euclidean3, mkConfig_apply, w]; field_simp [hd]; ring
  · simp [ContinuousLinearMap.pi_apply, inner_euclidean3, mkConfig_apply, w]
  · simp [ContinuousLinearMap.pi_apply, inner_euclidean3, mkConfig_apply, w]; field_simp [hd]; ring

private lemma isRegularPoint_jordanPower_vertical
    (ωBD F₀ V₀ κ lam : ℝ) (hF₀ : F₀ ≠ 0) (hω : 3 + 2 * ωBD ≠ 0)
    {I₃ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : positivePhaseSpace} {a₂ : EuclideanSpace ℝ (Fin 3)} {c₀ c₁ : ℝ}
    (h3 : HasFDerivAt I₃ ((innerSL ℝ a₂).coprod (innerSL ℝ (mkConfig c₀ c₁ 0))) x.1)
    (hdet :
      (legendreInvTransform ωBD (powerCoupling F₀ κ) x.1).2 0 * c₁ -
        (legendreInvTransform ωBD (powerCoupling F₀ κ) x.1).2 1 * c₀ ≠ 0) :
    TauCeti.IsRegularPoint
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, Fin 3 → ℝ)
      (fun y : positivePhaseSpace ↦
        ![jordanHamiltonian ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) y.1,
          phaseIX2OnU y, I₃ y.1]) x := by
  obtain ⟨hq0, hq1⟩ := (mem_positivePhaseSpace_iff x.1).mp x.2
  have hF0' : powerCoupling F₀ κ (x.1.1 1) ≠ 0 := by
    rw [powerCoupling_apply]; exact mul_ne_zero hF₀ (Real.rpow_pos_of_pos hq1 κ).ne'
  have hH := hasFDerivAt_jordanHamiltonian ωBD hq0.ne' hq1.ne' hF0' hω
    (hasDerivAt_powerCoupling F₀ κ (x.1.1 1) hq1.ne')
    (hasDerivAt_powerPotential V₀ lam (x.1.1 1) hq1.ne') (p := x.1.2)
  dsimp only at hH
  have hreg := isRegularPoint_vertical_block hH (hasFDerivAt_phaseIX2_raw x.1.1 x.1.2) h3 hdet
  rw [show (fun y : positivePhaseSpace ↦
      ![jordanHamiltonian ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) y.1,
        phaseIX2OnU y, I₃ y.1]) =
      (fun z ↦ ![jordanHamiltonian ωBD (powerCoupling F₀ κ) (powerPotential V₀ lam) z,
        -z.2 2, I₃ z]) ∘ Subtype.val from by ext y i; fin_cases i <;> rfl]
  exact TauCeti.IsRegularPoint.comp hreg (TauCeti.isRegularPoint_subtype_val x)

private lemma hasFDerivAt_phaseIX3 (q p : EuclideanSpace ℝ (Fin 3)) :
    ∃ a₂ : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt phaseIX3
        ((innerSL ℝ a₂).coprod (innerSL ℝ (mkConfig (-q 0) (3 * q 1) 0))) (q, p) := by
  have h := hasFDerivAt_neg_inner_eta (p := p)
    (hasFDerivAt_symX3_q (0, q)).differentiableAt.hasFDerivAt
  have hneg : -symX3_q (0, q) = mkConfig (-q 0) (3 * q 1) 0 := by
    ext i; fin_cases i <;> simp [symX3_q_apply, mkConfig_apply]
  rw [(funext phaseIX3_eq_neg_inner).symm, hneg] at h
  exact ⟨_, h⟩

private lemma hasFDerivAt_phaseIX3Bar (ωBD : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ positiveConfigDomain) (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ a₂ : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (phaseIX3Bar ωBD)
        ((innerSL ℝ a₂).coprod
          (innerSL ℝ (mkConfig (-(q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD))
            ((q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD) *
              (6 / (3 + modelBSq ωBD) * (q 1 / q 0))) 0))) (q, p) := by
  have h := hasFDerivAt_neg_inner_eta (p := p) (hasFDerivAt_symX3BarRepaired_q ωBD hq)
  have hneg : -symX3BarRepaired_q ωBD (0, q) =
      mkConfig (-(q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD))
        ((q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD) * (6 / (3 + modelBSq ωBD) * (q 1 / q 0))) 0 := by
    ext i; fin_cases i <;> simp [symX3BarRepaired_q_apply, mkConfig_apply, modelBSq_def]
  rw [(funext (phaseIX3Bar_eq_neg_inner ωBD)).symm, hneg] at h
  exact ⟨_, h⟩

private lemma modelA_vertical_det (ωBD F₀ : ℝ) {q p : EuclideanSpace ℝ (Fin 3)}
    (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0) (hω : 3 + 2 * ωBD ≠ 0) :
    let v := (legendreInvTransform ωBD (powerCoupling F₀ (1 / 2)) (q, p)).2
    v 0 * (3 * q 1) - v 1 * (-q 0) =
      ((1 + ωBD) * q 0 * p 0 + q 1 * p 1) / (q 0 ^ 2 * (3 + 2 * ωBD)) := by
  have hω2 := three_add_mul_two_ne_zero hω
  rw [legendreInvTransform_apply]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hq0, hq1, hω, hω2]; ring

private lemma modelB_vertical_det (ωBD F₀ : ℝ) {q p : EuclideanSpace ℝ (Fin 3)}
    (hq0 : q 0 ≠ 0) (hq1 : q 1 ≠ 0) (hω : 0 < 3 + 2 * ωBD) :
    let v := (legendreInvTransform ωBD (powerCoupling F₀ (modelBKappa ωBD)) (q, p)).2
    let P := q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD
    v 0 * (P * (6 / (3 + modelBSq ωBD) * (q 1 / q 0))) - v 1 * (-P) =
      -(modelBSq ωBD / (3 * q 0 ^ 2 * (3 + 2 * ωBD))) * phaseIX3Bar ωBD (q, p) := by
  have hs_pos := modelBSq_pos hω
  have hs_sq := modelBSq_sq hω.le
  have hs3 : 3 + modelBSq ωBD ≠ 0 := (by linarith : 0 < 3 + modelBSq ωBD).ne'
  rw [legendreInvTransform_apply, phaseIX3Bar_apply]
  simp only [mkConfig_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD = P
  generalize modelBSq ωBD = s at hs_pos hs_sq hs3 ⊢
  have hω_eq : ωBD = (s ^ 2 - 9) / 6 := by linarith
  rw [hω_eq]
  field_simp [hq0, hq1, hs_pos.ne', hs3]; ring

private lemma phaseIX3Bar_factor (ωBD : ℝ) {q p : EuclideanSpace ℝ (Fin 3)} (hq0 : q 0 ≠ 0) :
    phaseIX3Bar ωBD (q, p) =
      -(q 1 ^ beta1 ωBD * q 0 ^ beta2 ωBD) / ((3 + modelBSq ωBD) * q 0) *
        (p 0 * q 0 * (3 + modelBSq ωBD) - 6 * p 1 * q 1) := by
  have hs3 := three_add_modelBSq_ne_zero ωBD
  rw [phaseIX3Bar_apply]; field_simp [hq0, hs3]

private lemma not_ker_mfderiv_le_ker_of_pb1
    {F : positivePhaseSpace → Fin 3 → ℝ} (hInt : jordanSymplecticForm.IsIntegrableSystem F)
    {x : positivePhaseSpace}
    (hreg : TauCeti.IsRegularPoint
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, Fin 3 → ℝ) F x)
    {f : positivePhaseSpace → ℝ}
    (hpb : jordanSymplecticForm.poissonBracket (fun y ↦ F y 1) f x ≠ 0) :
    ¬ ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
        𝓘(ℝ, Fin 3 → ℝ) F x).ker ≤
      (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) f x).ker) :=
  fun hle ↦ hpb ((hInt.ker_mfderiv_le_ker_iff isNondegenerate_jordanSymplecticForm hreg f).mp hle 1)

/-- Model A integral map `(H_A, I_2, I_3) : positivePhaseSpace → (Fin 3 → ℝ)`. -/
def modelAIntegrals (ωBD F₀ V₀ : ℝ) (x : positivePhaseSpace) : Fin 3 → ℝ :=
  ![modelAHamOnU ωBD F₀ V₀ x, phaseIX2OnU x, phaseIX3OnU x]

lemma modelAIntegrals_apply (ωBD F₀ V₀ : ℝ) (x : positivePhaseSpace) :
    modelAIntegrals ωBD F₀ V₀ x =
      ![modelAHamOnU ωBD F₀ V₀ x, phaseIX2OnU x, phaseIX3OnU x] := by rfl

/-- Regularity criterion for `modelAIntegrals`: every point where
`(1 + ω_BD) a p_a + φ p_φ ≠ 0` is a regular point. -/
theorem modelA_isRegularPoint (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0) (hω : 3 + 2 * ωBD ≠ 0)
    {x : positivePhaseSpace}
    (hx : (1 + ωBD) * x.1.1 0 * x.1.2 0 + x.1.1 1 * x.1.2 1 ≠ 0) :
    TauCeti.IsRegularPoint
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, Fin 3 → ℝ) (modelAIntegrals ωBD F₀ V₀) x := by
  obtain ⟨hq0, hq1⟩ := (mem_positivePhaseSpace_iff x.1).mp x.2
  obtain ⟨a₂, h3⟩ := hasFDerivAt_phaseIX3 x.1.1 x.1.2
  have hdet :
      (legendreInvTransform ωBD (powerCoupling F₀ (1 / 2)) x.1).2 0 * (3 * x.1.1 1) -
        (legendreInvTransform ωBD (powerCoupling F₀ (1 / 2)) x.1).2 1 * (-x.1.1 0) ≠ 0 := by
    rw [show x.1 = (x.1.1, x.1.2) from (Prod.eta x.1).symm,
      modelA_vertical_det ωBD F₀ hq0.ne' hq1.ne' hω]
    exact div_ne_zero hx (mul_ne_zero (pow_ne_zero 2 hq0.ne') hω)
  rw [show modelAIntegrals ωBD F₀ V₀ = fun y : positivePhaseSpace ↦
      ![jordanHamiltonian ωBD (powerCoupling F₀ (1 / 2)) (powerPotential V₀ 1) y.1,
        phaseIX2OnU y, phaseIX3 y.1] from by ext y i; fin_cases i <;> rfl]
  exact isRegularPoint_jordanPower_vertical ωBD F₀ V₀ (1 / 2) 1 hF₀ hω h3 hdet

/-- **Liouville complete integrability of Model A**: `(H_A, I_2, I_3)` is an integrable
system on `positivePhaseSpace` with `jordanSymplecticForm`. -/
theorem modelA_isIntegrableSystem (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0) (hω : 3 + 2 * ωBD ≠ 0) :
    jordanSymplecticForm.IsIntegrableSystem (modelAIntegrals ωBD F₀ V₀) where
  contMDiff := by
    rw [contMDiff_pi_module_iff]
    intro i
    fin_cases i
    · exact contMDiff_modelAHamOnU ωBD F₀ V₀ hF₀
    · exact contMDiff_phaseIX2OnU
    · exact contMDiff_phaseIX3OnU
  poissonBracket_eq_zero := fin3_poissonBracket_zero_of_upper
    (poissonBracket_modelAHam_phaseIX2 ωBD F₀ V₀ hF₀ hω)
    (poissonBracket_modelAHam_phaseIX3 ωBD F₀ V₀ hF₀ hω)
    poissonBracket_phaseIX2_phaseIX3
  dense_setOf_isRegularPoint := by
    refine (dense_linear_p1_ne_zero (fun q ↦ (1 + ωBD) * q 0) (fun q ↦ q 1)
      fun q hq ↦ ((mem_positiveConfigDomain_iff q).mp hq).2.ne').mono fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq] at hx ⊢
    exact modelA_isRegularPoint ωBD F₀ V₀ hF₀ hω (by simpa [mul_assoc] using hx)
  two_mul_card_eq_finrank := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Fintype.card_fin]

/-- **Superintegrability of Model A**: `phaseIX4OnU` is a fourth smooth first integral of
`modelAHamOnU` whose differential does not vanish on `ker d(modelAIntegrals)` at any regular
point with `phaseIX3 ≠ 0`, and such regular points exist. -/
theorem modelA_superintegrable (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0) (hω : 3 + 2 * ωBD ≠ 0) :
    jordanSymplecticForm.IsFirstIntegral (modelAHamOnU ωBD F₀ V₀) (phaseIX4OnU ωBD F₀) ∧
      (∀ x : positivePhaseSpace,
        TauCeti.IsRegularPoint
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, Fin 3 → ℝ) (modelAIntegrals ωBD F₀ V₀) x →
        phaseIX3 x.1 ≠ 0 →
        ¬ ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
              𝓘(ℝ, Fin 3 → ℝ) (modelAIntegrals ωBD F₀ V₀) x).ker ≤
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
              (phaseIX4OnU ωBD F₀) x).ker)) ∧
      ∃ x : positivePhaseSpace,
        TauCeti.IsRegularPoint
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, Fin 3 → ℝ) (modelAIntegrals ωBD F₀ V₀) x ∧
        ¬ ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
              𝓘(ℝ, Fin 3 → ℝ) (modelAIntegrals ωBD F₀ V₀) x).ker ≤
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
              (phaseIX4OnU ωBD F₀) x).ker) := by
  have hfirst : jordanSymplecticForm.IsFirstIntegral
      (modelAHamOnU ωBD F₀ V₀) (phaseIX4OnU ωBD F₀) :=
    TauCeti.SmoothTwoForm.isFirstIntegral_iff.mpr fun x ↦ by
      rw [← TauCeti.SmoothTwoForm.neg_poissonBracket,
        poissonBracket_modelAHam_phaseIX4 ωBD F₀ V₀ hF₀ hω x, neg_zero]
  have hind : ∀ x : positivePhaseSpace,
      TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
        𝓘(ℝ, Fin 3 → ℝ) (modelAIntegrals ωBD F₀ V₀) x →
      phaseIX3 x.1 ≠ 0 →
      ¬ ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
            𝓘(ℝ, Fin 3 → ℝ) (modelAIntegrals ωBD F₀ V₀) x).ker ≤
        (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
            (phaseIX4OnU ωBD F₀) x).ker) := by
    intro x hreg h3
    refine not_ker_mfderiv_le_ker_of_pb1 (modelA_isIntegrableSystem ωBD F₀ V₀ hF₀ hω) hreg ?_
    rw [show (fun y ↦ modelAIntegrals ωBD F₀ V₀ y 1) = phaseIX2OnU from rfl,
      poissonBracket_phaseIX2_phaseIX4]
    exact mul_ne_zero (by norm_num) h3
  let x₀ : positivePhaseSpace := ⟨(mkConfig 1 1 0, mkConfig 0 1 0),
    (mem_positivePhaseSpace_iff _).mpr
      ⟨by norm_num [mkConfig_apply], by norm_num [mkConfig_apply]⟩⟩
  have hreg₀ := modelA_isRegularPoint ωBD F₀ V₀ hF₀ hω (x := x₀) (by simp [x₀, mkConfig_apply])
  exact ⟨hfirst, hind, x₀, hreg₀, hind x₀ hreg₀ (by simp [x₀, phaseIX3_apply, mkConfig_apply])⟩

/-- Model B integral map `(H_B, I_2, \bar{I}_3) : positivePhaseSpace → (Fin 3 → ℝ)`. -/
def modelBIntegrals (ωBD F₀ V₀ : ℝ) (x : positivePhaseSpace) : Fin 3 → ℝ :=
  ![modelBHamOnU ωBD F₀ V₀ x, phaseIX2OnU x, phaseIX3BarOnU ωBD x]

lemma modelBIntegrals_apply (ωBD F₀ V₀ : ℝ) (x : positivePhaseSpace) :
    modelBIntegrals ωBD F₀ V₀ x =
      ![modelBHamOnU ωBD F₀ V₀ x, phaseIX2OnU x, phaseIX3BarOnU ωBD x] := by rfl

/-- Regularity criterion for `modelBIntegrals`: every point where `phaseIX3Bar ωBD x.1 ≠ 0`
is a regular point whenever `F₀ ≠ 0` and `0 < 3 + 2 * ω_BD`. -/
theorem modelB_isRegularPoint_of_phaseIX3Bar_ne_zero (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0)
    (hω : 0 < 3 + 2 * ωBD) {x : positivePhaseSpace} (hx : phaseIX3Bar ωBD x.1 ≠ 0) :
    TauCeti.IsRegularPoint
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      𝓘(ℝ, Fin 3 → ℝ) (modelBIntegrals ωBD F₀ V₀) x := by
  obtain ⟨hq0, hq1⟩ := (mem_positivePhaseSpace_iff x.1).mp x.2
  have hq_pos : x.1.1 ∈ positiveConfigDomain := (mem_positiveConfigDomain_iff _).mpr ⟨hq0, hq1⟩
  obtain ⟨a₂, h3⟩ := hasFDerivAt_phaseIX3Bar ωBD hq_pos x.1.2
  have hdet :
      (legendreInvTransform ωBD (powerCoupling F₀ (modelBKappa ωBD)) x.1).2 0 *
          ((x.1.1 1 ^ beta1 ωBD * x.1.1 0 ^ beta2 ωBD) *
            (6 / (3 + modelBSq ωBD) * (x.1.1 1 / x.1.1 0))) -
        (legendreInvTransform ωBD (powerCoupling F₀ (modelBKappa ωBD)) x.1).2 1 *
          (-(x.1.1 1 ^ beta1 ωBD * x.1.1 0 ^ beta2 ωBD)) ≠ 0 := by
    rw [show x.1 = (x.1.1, x.1.2) from (Prod.eta x.1).symm,
      modelB_vertical_det ωBD F₀ hq0.ne' hq1.ne' hω]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (modelBSq_pos hω).ne'
      (mul_ne_zero (mul_ne_zero three_ne_zero (pow_ne_zero 2 hq0.ne')) hω.ne'))) hx
  rw [show modelBIntegrals ωBD F₀ V₀ = fun y : positivePhaseSpace ↦
      ![jordanHamiltonian ωBD (powerCoupling F₀ (modelBKappa ωBD))
          (powerPotential V₀ (modelBLam ωBD)) y.1,
        phaseIX2OnU y, phaseIX3Bar ωBD y.1] from by ext y i; fin_cases i <;> rfl]
  exact isRegularPoint_jordanPower_vertical ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD)
    hF₀ hω.ne' h3 hdet

/-- **Liouville complete integrability of Model B**: `(H_B, I_2, \bar{I}_3)` is an integrable
system on `positivePhaseSpace` with `jordanSymplecticForm` whenever `F₀ ≠ 0` and
`0 < 3 + 2 * ω_BD`. -/
theorem modelB_isIntegrableSystem (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0) (hω : 0 < 3 + 2 * ωBD) :
    jordanSymplecticForm.IsIntegrableSystem (modelBIntegrals ωBD F₀ V₀) where
  contMDiff := by
    rw [contMDiff_pi_module_iff]
    intro i
    fin_cases i
    · exact contMDiff_modelBHamOnU ωBD F₀ V₀ hF₀
    · exact contMDiff_phaseIX2OnU
    · exact contMDiff_phaseIX3BarOnU ωBD
  poissonBracket_eq_zero := fin3_poissonBracket_zero_of_upper
    (poissonBracket_modelBHam_phaseIX2 ωBD F₀ V₀ hF₀ hω)
    (poissonBracket_modelBHam_phaseIX3Bar ωBD F₀ V₀ hF₀ hω)
    (poissonBracket_phaseIX2_phaseIX3Bar ωBD)
  dense_setOf_isRegularPoint := by
    refine (dense_linear_p1_ne_zero (fun q ↦ (3 + modelBSq ωBD) * q 0) (fun q ↦ -6 * q 1)
      fun q hq ↦ mul_ne_zero (by norm_num)
        ((mem_positiveConfigDomain_iff q).mp hq).2.ne').mono fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨hq0, hq1⟩ := (mem_positivePhaseSpace_iff x.1).mp x.2
    refine modelB_isRegularPoint_of_phaseIX3Bar_ne_zero ωBD F₀ V₀ hF₀ hω ?_
    rw [show x.1 = (x.1.1, x.1.2) from (Prod.eta x.1).symm, phaseIX3Bar_factor ωBD hq0.ne']
    have hP : -(x.1.1 1 ^ beta1 ωBD * x.1.1 0 ^ beta2 ωBD) /
        ((3 + modelBSq ωBD) * x.1.1 0) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (mul_ne_zero
        (Real.rpow_pos_of_pos hq1 _).ne' (Real.rpow_pos_of_pos hq0 _).ne'))
        (mul_ne_zero (three_add_modelBSq_ne_zero ωBD) hq0.ne')
    refine mul_ne_zero hP fun h0 ↦ hx (by linear_combination h0)
  two_mul_card_eq_finrank := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Fintype.card_fin]

/-- **Superintegrability of Model B**: `phaseIX4BarOnU` is a fourth smooth first integral of
`modelBHamOnU` whose differential does not vanish on `ker d(modelBIntegrals)` at any point
where `phaseIX3Bar ≠ 0`, and such regular points exist. -/
theorem modelB_superintegrable (ωBD F₀ V₀ : ℝ) (hF₀ : F₀ ≠ 0) (hω : 0 < 3 + 2 * ωBD) :
    jordanSymplecticForm.IsFirstIntegral (modelBHamOnU ωBD F₀ V₀) (phaseIX4BarOnU ωBD F₀) ∧
      (∀ x : positivePhaseSpace, phaseIX3Bar ωBD x.1 ≠ 0 →
        TauCeti.IsRegularPoint
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, Fin 3 → ℝ) (modelBIntegrals ωBD F₀ V₀) x ∧
        ¬ ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
              𝓘(ℝ, Fin 3 → ℝ) (modelBIntegrals ωBD F₀ V₀) x).ker ≤
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
              (phaseIX4BarOnU ωBD F₀) x).ker)) ∧
      ∃ x : positivePhaseSpace,
        TauCeti.IsRegularPoint
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
          𝓘(ℝ, Fin 3 → ℝ) (modelBIntegrals ωBD F₀ V₀) x ∧
        ¬ ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
              𝓘(ℝ, Fin 3 → ℝ) (modelBIntegrals ωBD F₀ V₀) x).ker ≤
          (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
              (phaseIX4BarOnU ωBD F₀) x).ker) := by
  have hfirst : jordanSymplecticForm.IsFirstIntegral
      (modelBHamOnU ωBD F₀ V₀) (phaseIX4BarOnU ωBD F₀) :=
    TauCeti.SmoothTwoForm.isFirstIntegral_iff.mpr fun x ↦ by
      rw [← TauCeti.SmoothTwoForm.neg_poissonBracket,
        poissonBracket_modelBHam_phaseIX4Bar ωBD F₀ V₀ hF₀ hω x, neg_zero]
  have hind : ∀ x : positivePhaseSpace, phaseIX3Bar ωBD x.1 ≠ 0 →
      TauCeti.IsRegularPoint 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
        𝓘(ℝ, Fin 3 → ℝ) (modelBIntegrals ωBD F₀ V₀) x ∧
      ¬ ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
            𝓘(ℝ, Fin 3 → ℝ) (modelBIntegrals ωBD F₀ V₀) x).ker ≤
        (mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
            (phaseIX4BarOnU ωBD F₀) x).ker) := by
    intro x h3
    have hreg := modelB_isRegularPoint_of_phaseIX3Bar_ne_zero ωBD F₀ V₀ hF₀ hω h3
    refine ⟨hreg, not_ker_mfderiv_le_ker_of_pb1
      (modelB_isIntegrableSystem ωBD F₀ V₀ hF₀ hω) hreg ?_⟩
    rw [show (fun y ↦ modelBIntegrals ωBD F₀ V₀ y 1) = phaseIX2OnU from rfl,
      poissonBracket_phaseIX2_phaseIX4Bar]
    exact neg_ne_zero.mpr h3
  let x₀ : positivePhaseSpace := ⟨(mkConfig 1 1 0, mkConfig 1 0 0),
    (mem_positivePhaseSpace_iff _).mpr
      ⟨by norm_num [mkConfig_apply], by norm_num [mkConfig_apply]⟩⟩
  obtain ⟨hreg₀, hker₀⟩ := hind x₀ (by simp [x₀, phaseIX3Bar_apply, mkConfig_apply])
  exact ⟨hfirst, hind, x₀, hreg₀, hker₀⟩

end Papers.arxiv_2206_03302

end
