module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Cazeaux, Drake Clark, Rebecca Engelke,
   Philip Kim, Mitchell Luskin, "Relaxation and domain wall structure of bilayer moire systems",
   arXiv:2211.12274 (v1), https://arxiv.org/abs/2211.12274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12274.Geometry
public import Papers.arxiv_2211_12274.PeriodicLatticeSobolev
public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

import PaperLib.Analysis.Fourier.PeriodicSobolev.Compactness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Maps.OpenQuotient
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Twisted Bilayer Rescaling, Direct Method Existence, and Energy-Norm Estimate

This module formalizes the twisted bilayer rescaling, weak sequential lower semicontinuity,
Tonelli direct-method existence of periodic relaxation minimizers, and the inverse-sine
$W^{1,2}(\Gamma_0)$ gradient-norm estimate from Section 4.1 of Cazeaux, Clark, Engelke, Kim,
and Luskin (`arXiv:2211.12274v1`), under standard Lean axioms.

## Main declarations

* `twistedRefMatrix`, `det_twistedRefMatrix`, `twistedLayer1_inv_sub_twistedLayer2_inv`,
  `twistedMoireMatrix_eq`, `twistedDisregistry12_eq`, `twistedDisregistry21_eq`,
  `twistedDisregistry_pullback_eq`: rescaled reference matrix $A_0 = J A$, moiré matrix
  $A_{\mathcal{M}} = (2\sin(\theta/2))^{-1} A_0$, disregistry formulas, and pullback to $\Gamma_0$.
* `torusPotential`, `twistedInterlayerEnergy`, `twistedTotalEnergy`,
  `twistedInterlayerEnergy_zero`, `twistedTotalEnergy_zero`, `twistedInterlayerEnergy_ge_min`:
  descended torus GSFE potential, rescaled interlayer misfit energy, total rescaled energy
  $\mathcal{E}_0^\theta[\mathbf{u}]$, zero-displacement evaluation, and minimum lower bound.
* `isWeakSeqLowerSemicontinuous_latticeIntralayerEnergy`,
  `tendsto_twistedInterlayerEnergy_of_weak_tendsto`,
  `isWeakSeqLowerSemicontinuous_twistedTotalEnergy`, `exists_twistedBilayerMinimizer`,
  `exists_twistedBilayerMinimizer_of_contDiff`, `twistedBilayerMinimizer_norm_le`,
  `exists_twistedBilayerMinimizer_and_norm_le`,
  `exists_twistedBilayerMinimizer_and_norm_le_of_sin_pos`: weak sequential lower semicontinuity,
  compactness continuity of the interlayer term, direct-method existence of minimizers in
  $W^{1,2}_0(\Gamma_0)$, and the $O(|\sin(\theta/2)|^{-1})$ Sobolev norm bound.

## Source correspondence

* `Revision.tex`, Section 4.1:
  twisted moiré rescaling onto $\Gamma_0 = \mathbb{R}^2 / A_0 \mathbb{Z}^2$ (Eq. `\eqref{eq:}`
  and `\eqref{eq:twistPN}`) and Theorem `\ref{thm:est}` (existence of minimizers in
  $W^{1,2}_0(\Gamma_0)$ and inverse-sine $W^{1,2}$ norm bound).

## Formalization Notes

* In `Revision.tex` Section 4.1 Theorem `\ref{thm:est}` (`Revision.tex:546`), the prefactor on
  the right-hand side of the Sobolev norm estimate is written $(2\sin(\theta/2))^{-1}$ for
  arbitrary angles $\theta$ not an integer multiple of $\pi$. When $\sin(\theta/2) < 0$ (for
  example $\theta = -\pi/180 \in (-\pi, 0)$), the literal right-hand side
  $(2\sin(\theta/2))^{-1}(\cdots)^{1/2}$ is strictly negative whereas $\|\mathbf{u}^*\|_{1,2} \ge 0$
  (counterexample `twistedBilayer_unabs_bound_counterexample` in
  `Papers.arxiv_2211_12274.TwistGrapheneWitness`). Taking the square root of
  $(4\sin^2(\theta/2))^{-1}$ yields the absolute-value prefactor $(2|\sin(\theta/2)|)^{-1}$
  (`twistedBilayerMinimizer_norm_le`), which reduces to $(2\sin(\theta/2))^{-1}$ whenever
  $\sin(\theta/2) > 0$ (`exists_twistedBilayerMinimizer_and_norm_le_of_sin_pos`).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2211_12274

/-! ### 1. Twisted Bilayer Moiré Geometry & Disregistry Identities -/

section TwistedGeometry

/-- Rescaled angle-independent reference lattice fundamental matrix $A_0 = J A$. -/
def twistedRefMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotNegHalfPi * A

/-- Definitional unfolding of `twistedRefMatrix`. -/
theorem twistedRefMatrix_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    twistedRefMatrix A = rotNegHalfPi * A := rfl

/-- Explicit matrix representation of `twistedRefMatrix A` as `!![0, 1; -1, 0] * A`. -/
theorem twistedRefMatrix_eq_matrix (A : Matrix (Fin 2) (Fin 2) ℝ) :
    twistedRefMatrix A = !![0, 1; -1, 0] * A := by
  rw [twistedRefMatrix_def, rotNegHalfPi_eq]

/-- Determinant of `twistedRefMatrix A` equals $\det A$. -/
@[simp]
theorem det_twistedRefMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (twistedRefMatrix A).det = A.det := by
  rw [twistedRefMatrix_def, Matrix.det_mul, rotNegHalfPi_def, det_rot2D, one_mul]

/-- `twistedRefMatrix A` is nonsingular whenever $\det A \neq 0$. -/
theorem det_twistedRefMatrix_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    (twistedRefMatrix A).det ≠ 0 := by
  rw [det_twistedRefMatrix]; exact hA

private lemma rot2D_sub_rot2D_neg (φ : ℝ) :
    rot2D φ - rot2D (-φ) = (-2 * Real.sin φ) • rotNegHalfPi := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.sin_neg] <;> ring

/-- Difference of inverse twisted layer matrices:
$A_1(\theta)^{-1} - A_2(\theta)^{-1} = -2 \sin(\theta / 2)\, A^{-1} J$ for $\det A \neq 0$. -/
theorem twistedLayer1_inv_sub_twistedLayer2_inv (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.det ≠ 0) (θ : ℝ) :
    (twistedLayer1 A θ)⁻¹ - (twistedLayer2 A θ)⁻¹ =
      (-2 * Real.sin (θ / 2)) • (A⁻¹ * rotNegHalfPi) := by
  have h1 : (twistedLayer1 A θ)⁻¹ = A⁻¹ * rot2D (θ / 2) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [twistedLayer1_def, mul_assoc, ← mul_assoc A A⁻¹,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), one_mul,
      ← rot2D_add, show -θ / 2 + θ / 2 = 0 by ring, rot2D_zero]
  have h2 : (twistedLayer2 A θ)⁻¹ = A⁻¹ * rot2D (-θ / 2) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [twistedLayer2_def, mul_assoc, ← mul_assoc A A⁻¹,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), one_mul,
      ← rot2D_add, show θ / 2 + -θ / 2 = 0 by ring, rot2D_zero]
  rw [h1, h2, ← mul_sub, neg_div, rot2D_sub_rot2D_neg (θ / 2), Matrix.mul_smul]

/-- Twisted bilayer moiré matrix $A_{\mathcal{M}} = (2 \sin(\theta / 2))^{-1} A_0$. -/
theorem twistedMoireMatrix_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (θ : ℝ) (hsin : Real.sin (θ / 2) ≠ 0) :
    moireMatrix (twistedLayer1 A θ) (twistedLayer2 A θ) =
      (2 * Real.sin (θ / 2))⁻¹ • twistedRefMatrix A := by
  rw [moireMatrix_def, twistedLayer1_inv_sub_twistedLayer2_inv A hA θ]
  refine Matrix.inv_eq_right_inv ?_
  rw [twistedRefMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_assoc A⁻¹ rotNegHalfPi (rotNegHalfPi * A),
    ← mul_assoc rotNegHalfPi rotNegHalfPi A, rotNegHalfPi_mul_self,
    Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)]
  have hscalar : (-2 * Real.sin (θ / 2)) * (2 * Real.sin (θ / 2))⁻¹ = -1 := by field_simp [hsin]
  rw [hscalar, smul_neg, neg_smul, neg_neg, one_smul]

private lemma one_sub_rot2D_two_mul (φ : ℝ) :
    1 - rot2D (2 * φ) = (2 * Real.sin φ) • (rotNegHalfPi * rot2D φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.one_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_sub, zero_ne_one, rot2D_apply_zero_zero,
      rot2D_apply_zero_one, rot2D_apply_one_zero, rot2D_apply_one_one, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, rotNegHalfPi_apply_zero_zero,
      rotNegHalfPi_apply_zero_one, rotNegHalfPi_apply_one_zero, rotNegHalfPi_apply_one_one]
  · nlinarith [Real.sin_sq_add_cos_sq φ, Real.cos_two_mul φ]
  · rw [Real.sin_two_mul]; ring
  · rw [Real.sin_two_mul]; ring
  · nlinarith [Real.sin_sq_add_cos_sq φ, Real.cos_two_mul φ]

/-- Twisted linear disregistry of layer 1 relative to layer 2:
$\mathbf{b}_{1 \to 2}^{\mathrm{lin}}(\mathbf{x}) =
2 \sin(\theta / 2) J R_{\theta / 2} \mathbf{x}$. -/
theorem twistedDisregistry12_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (θ : ℝ) (x : Fin 2 → ℝ) :
    disregistryLin12 (twistedLayer1 A θ) (twistedLayer2 A θ) x =
      (2 * Real.sin (θ / 2)) • (rotNegHalfPi * rot2D (θ / 2)).mulVec x := by
  rw [disregistryLin12_apply, twistedLayer2_mul_inv_twistedLayer1 A hA θ,
    show θ = 2 * (θ / 2) by ring, one_sub_rot2D_two_mul (θ / 2), Matrix.smul_mulVec]
  ring_nf

/-- Twisted linear disregistry of layer 2 relative to layer 1:
$\mathbf{b}_{2 \to 1}^{\mathrm{lin}}(\mathbf{x}) =
-2 \sin(\theta / 2) J R_{-\theta / 2} \mathbf{x}$. -/
theorem twistedDisregistry21_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (θ : ℝ) (x : Fin 2 → ℝ) :
    disregistryLin21 (twistedLayer1 A θ) (twistedLayer2 A θ) x =
      (-2 * Real.sin (θ / 2)) • (rotNegHalfPi * rot2D (-θ / 2)).mulVec x := by
  rw [disregistryLin21_apply, twistedLayer1_mul_inv_twistedLayer2 A hA θ,
    show -θ = 2 * (-θ / 2) by ring, one_sub_rot2D_two_mul (-θ / 2), neg_div,
    Real.sin_neg, Matrix.smul_mulVec]
  ring_nf

private lemma rotNegHalfPi_mul_rot2D_mul_self_neg (φ : ℝ) :
    (rotNegHalfPi * rot2D φ) * (rotNegHalfPi * rot2D (-φ)) = -1 := by
  calc
    (rotNegHalfPi * rot2D φ) * (rotNegHalfPi * rot2D (-φ))
        = rotNegHalfPi * (rot2D φ * rotNegHalfPi) * rot2D (-φ) := by simp only [mul_assoc]
    _ = (rotNegHalfPi * rotNegHalfPi) * (rot2D φ * rot2D (-φ)) := by
        rw [rot2D_mul_rotNegHalfPi]; simp only [mul_assoc]
    _ = (-1) * 1 := by
        rw [rotNegHalfPi_mul_self, ← rot2D_add, add_neg_cancel, rot2D_zero]
    _ = -1 := by simp

/-- Pullback of the local interlayer stacking fault energy onto $\Gamma_0$. -/
theorem twistedDisregistry_pullback_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (θ : ℝ) (hsin : Real.sin (θ / 2) ≠ 0)
    (Φ₀ Φ₁ Φ₂ Ψ₀ : (Fin 2 → ℝ) → ℝ)
    (h₁ : ∀ y, Φ₀ y = Φ₁ ((2 * Real.sin (θ / 2)) • (rotNegHalfPi * rot2D (θ / 2)).mulVec y))
    (h₂ : ∀ y, Φ₀ y = Φ₂ ((-2 * Real.sin (θ / 2)) • (rotNegHalfPi * rot2D (-θ / 2)).mulVec y))
    (hΨ : ∀ xHat, Ψ₀ xHat = Φ₀ ((2 * Real.sin (θ / 2))⁻¹ • xHat))
    (x v : Fin 2 → ℝ) :
    Φ₁ (disregistryLin12 (twistedLayer1 A θ) (twistedLayer2 A θ) x + v) +
        Φ₂ (disregistryLin21 (twistedLayer1 A θ) (twistedLayer2 A θ) x - v) =
      Ψ₀ ((2 * Real.sin (θ / 2)) • x - (rotNegHalfPi * rot2D (-θ / 2)).mulVec v) +
        Ψ₀ ((2 * Real.sin (θ / 2)) • x - (rotNegHalfPi * rot2D (θ / 2)).mulVec v) := by
  let s : ℝ := Real.sin (θ / 2)
  have hs2 : (2 * s) * (2 * s)⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero two_ne_zero hsin)
  let xHat : Fin 2 → ℝ := (2 * s) • x
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := rotNegHalfPi * rot2D (θ / 2)
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := rotNegHalfPi * rot2D (-θ / 2)
  have harg1 : (2 * s) • M₁.mulVec ((2 * s)⁻¹ • (xHat - M₂.mulVec v)) =
      disregistryLin12 (twistedLayer1 A θ) (twistedLayer2 A θ) x + v := by
    rw [Matrix.mulVec_smul, smul_smul, hs2, one_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    dsimp only [M₁, M₂, xHat]
    rw [show (-θ / 2 : ℝ) = -(θ / 2) by ring, rotNegHalfPi_mul_rot2D_mul_self_neg (θ / 2),
      Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, sub_neg_eq_add,
      twistedDisregistry12_eq A hA θ x]
  have harg2 : (-2 * s) • M₂.mulVec ((2 * s)⁻¹ • (xHat - M₁.mulVec v)) =
      disregistryLin21 (twistedLayer1 A θ) (twistedLayer2 A θ) x - v := by
    have hprod : M₂ * M₁ = -1 := by
      dsimp only [M₁, M₂]
      rw [show (θ / 2 : ℝ) = -(-θ / 2) by ring]
      exact rotNegHalfPi_mul_rot2D_mul_self_neg (-θ / 2)
    have hneg2 : (-2 * s) * (2 * s)⁻¹ = -1 := by
      rw [show (-2 * s : ℝ) = -(2 * s) by ring, neg_mul, hs2]
    rw [Matrix.mulVec_smul, smul_smul, hneg2, neg_one_smul, Matrix.mulVec_sub,
      neg_sub, Matrix.mulVec_mulVec, hprod, Matrix.neg_mulVec, Matrix.one_mulVec]
    dsimp only [xHat, M₂, s]
    rw [twistedDisregistry21_eq A hA θ x, Matrix.mulVec_smul, sub_eq_add_neg, add_comm,
      ← neg_smul, ← sub_eq_add_neg]
    congr 2
    ring
  rw [hΨ (xHat - M₂.mulVec v), hΨ (xHat - M₁.mulVec v), h₁ _, h₂ _, harg1, harg2]

end TwistedGeometry

/-! ### 2. Rescaled Twisted Bilayer Energy on `W^{1,2}_{per}(\Gamma_0)` -/

section RescaledEnergy

/-- Descended torus potential on $(\mathbb{R}/\mathbb{Z})^2$ induced by an $A_0$-periodic
potential $\Psi_0 : \mathbb{R}^2 \to \mathbb{R}$. -/
def torusPotential (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (Ψ₀ : (Fin 2 → ℝ) → ℝ)
    (z : UnitAddTorus (Fin 2)) : ℝ :=
  Ψ₀ (A₀.mulVec (fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ)))

/-- Definitional unfolding of `torusPotential`. -/
theorem torusPotential_def (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (Ψ₀ : (Fin 2 → ℝ) → ℝ)
    (z : UnitAddTorus (Fin 2)) :
    torusPotential A₀ Ψ₀ z =
      Ψ₀ (A₀.mulVec (fun i ↦ (AddCircle.equivIco 1 0 (z i) : ℝ))) :=
  rfl

/-- Evaluation of `torusPotential A₀ Ψ₀` on quotient torus coordinates. -/
theorem torusPotential_coe (A₀ : Matrix (Fin 2) (Fin 2) ℝ) {Ψ₀ : (Fin 2 → ℝ) → ℝ}
    (hper : IsLatticePeriodic A₀ Ψ₀) (ξ : Fin 2 → ℝ) :
    torusPotential A₀ Ψ₀ (fun i ↦ (ξ i : UnitAddCircle)) = Ψ₀ (A₀.mulVec ξ) := by
  let r : Fin 2 → ℝ := fun i ↦ (AddCircle.equivIco 1 0 (ξ i : UnitAddCircle) : ℝ)
  have hdiff : ∀ i : Fin 2, ∃ n : ℤ, (n : ℝ) = r i - ξ i := fun i ↦ by
    have hcoe : (r i : UnitAddCircle) = (ξ i : UnitAddCircle) :=
      AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ))
    have hzero : ((r i - ξ i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hcoe, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hzero
    exact ⟨n, by simpa using hn⟩
  choose n hn using hdiff
  have hr_eq : r = ξ + fun i ↦ (n i : ℝ) := by ext i; simp only [Pi.add_apply, hn i]; ring
  rw [torusPotential_def]
  change Ψ₀ (A₀.mulVec r) = Ψ₀ (A₀.mulVec ξ)
  rw [hr_eq, Matrix.mulVec_add, (isLatticePeriodic_iff_int A₀ Ψ₀).mp hper]

private def funFinTwoHomeomorph (α : Type*) [TopologicalSpace α] :
    (Fin 2 → α) ≃ₜ α × α where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_; fin_cases i
    · exact continuous_fst
    · exact continuous_snd

/-- Continuity of `torusPotential A₀ Ψ₀` on $(\mathbb{R}/\mathbb{Z})^2$. -/
theorem continuous_torusPotential (A₀ : Matrix (Fin 2) (Fin 2) ℝ) {Ψ₀ : (Fin 2 → ℝ) → ℝ}
    (hcont : Continuous Ψ₀) (hper : IsLatticePeriodic A₀ Ψ₀) :
    Continuous (torusPotential A₀ Ψ₀) := by
  let q1 : ℝ → UnitAddCircle := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  have hq1 : IsOpenQuotientMap q1 := QuotientAddGroup.isOpenQuotientMap_mk
  let q : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun ξ i ↦ q1 (ξ i)
  have hopen : IsOpenMap q := by
    let e₁ := funFinTwoHomeomorph ℝ
    let e₂ := funFinTwoHomeomorph UnitAddCircle
    have hcomp_q : q = e₂.symm ∘ Prod.map q1 q1 ∘ e₁ := by ext ξ i; fin_cases i <;> rfl
    rw [hcomp_q]
    exact e₂.symm.isOpenMap.comp ((hq1.isOpenMap.prodMap hq1.isOpenMap).comp e₁.isOpenMap)
  have hq : IsOpenQuotientMap q :=
    ⟨Function.Surjective.piMap fun _ ↦ hq1.surjective,
      continuous_pi fun i ↦ hq1.continuous.comp (continuous_apply i), hopen⟩
  rw [← hq.continuous_comp_iff]
  have hcomp : torusPotential A₀ Ψ₀ ∘ q = fun ξ : Fin 2 → ℝ ↦ Ψ₀ (A₀.mulVec ξ) := by
    ext ξ; exact torusPotential_coe A₀ hper ξ
  rw [hcomp]
  exact hcont.comp A₀.mulVecLin.continuous_of_finiteDimensional

/-- Global boundedness of `torusPotential A₀ Ψ₀` on $(\mathbb{R}/\mathbb{Z})^2$. -/
theorem bounded_torusPotential (A₀ : Matrix (Fin 2) (Fin 2) ℝ) {Ψ₀ : (Fin 2 → ℝ) → ℝ}
    (hcont : Continuous Ψ₀) (hper : IsLatticePeriodic A₀ Ψ₀) :
    ∃ M : ℝ, ∀ z : UnitAddTorus (Fin 2), |torusPotential A₀ Ψ₀ z| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_range (continuous_torusPotential A₀ hcont hper).norm).bddAbove
  exact ⟨M, fun z ↦ hM ⟨z, rfl⟩⟩

private lemma range_torusPotential_eq (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (hA₀ : A₀.det ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hper : IsLatticePeriodic A₀ Ψ₀) :
    Set.range (torusPotential A₀ Ψ₀) = Set.range Ψ₀ := by
  ext y
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨_, hz⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  refine ⟨fun i ↦ (A₀⁻¹.mulVec x i : UnitAddCircle), ?_⟩
  rw [torusPotential_coe A₀ hper, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A₀ (isUnit_iff_ne_zero.mpr hA₀), Matrix.one_mulVec, hx]

/-- Equality of global infima
$\inf_{\mathbb{R}^2} \Psi_0 = \inf_{\mathbb{T}^2} \Psi_0^{\mathrm{per}}$. -/
theorem sInf_range_Ψ₀_eq (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (hA₀ : A₀.det ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hper : IsLatticePeriodic A₀ Ψ₀) :
    sInf (Set.range Ψ₀) = sInf (Set.range (torusPotential A₀ Ψ₀)) :=
  congrArg sInf (range_torusPotential_eq A₀ hA₀ hper).symm

private lemma sInf_range_le_torusPotential (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (hA₀ : A₀.det ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀) (hper : IsLatticePeriodic A₀ Ψ₀)
    (z : UnitAddTorus (Fin 2)) :
    sInf (Set.range Ψ₀) ≤ torusPotential A₀ Ψ₀ z := by
  rw [sInf_range_Ψ₀_eq A₀ hA₀ hper]
  exact csInf_le (isCompact_range (continuous_torusPotential A₀ hcont hper)).bddBelow ⟨z, rfl⟩

/-- Rescaled interlayer misfit energy $\mathcal{E}^\theta_{\mathrm{inter}}[\mathbf{v}]$ on
`PeriodicVecH1`. -/
def twistedInterlayerEnergy (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) (v : PeriodicVecH1) : ℝ :=
  (|A.det| / (4 * Real.sin (θ / 2) ^ 2)) *
    ∫ z : UnitAddTorus (Fin 2), (1 / 2 : ℝ) *
      (torusPotential (twistedRefMatrix A) Ψ₀
        (z - fun i ↦ (((twistedRefMatrix A)⁻¹ * (rotNegHalfPi * rot2D (θ / 2))).mulVec
          ![v.fst.val z, v.snd.val z] i : UnitAddCircle)) +
       torusPotential (twistedRefMatrix A) Ψ₀
        (z - fun i ↦ (((twistedRefMatrix A)⁻¹ * (rotNegHalfPi * rot2D (-θ / 2))).mulVec
          ![v.fst.val z, v.snd.val z] i : UnitAddCircle)))

/-- Definitional unfolding of `twistedInterlayerEnergy`. -/
theorem twistedInterlayerEnergy_def (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) (v : PeriodicVecH1) :
    twistedInterlayerEnergy A θ Ψ₀ v =
      (|A.det| / (4 * Real.sin (θ / 2) ^ 2)) *
        ∫ z : UnitAddTorus (Fin 2), (1 / 2 : ℝ) *
          (torusPotential (twistedRefMatrix A) Ψ₀
            (z - fun i ↦ (((twistedRefMatrix A)⁻¹ * (rotNegHalfPi * rot2D (θ / 2))).mulVec
              ![v.fst.val z, v.snd.val z] i : UnitAddCircle)) +
           torusPotential (twistedRefMatrix A) Ψ₀
            (z - fun i ↦ (((twistedRefMatrix A)⁻¹ * (rotNegHalfPi * rot2D (-θ / 2))).mulVec
              ![v.fst.val z, v.snd.val z] i : UnitAddCircle))) :=
  rfl

/-- Total rescaled twisted bilayer energy
$\mathcal{E}_0^\theta[\mathbf{u}] = 2 \mathcal{E}^0_{\mathrm{intra}}[\mathbf{u}] +
\mathcal{E}^\theta_{\mathrm{inter}}[2\mathbf{u}]$ on `PeriodicVecH1`. -/
def twistedTotalEnergy (A : Matrix (Fin 2) (Fin 2) ℝ) (lam mu θ : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) (u : PeriodicVecH1) : ℝ :=
  2 * latticeIntralayerEnergy (twistedRefMatrix A) lam mu u +
    twistedInterlayerEnergy A θ Ψ₀ ((2 : ℝ) • u)

/-- Definitional unfolding of `twistedTotalEnergy`. -/
theorem twistedTotalEnergy_def (A : Matrix (Fin 2) (Fin 2) ℝ) (lam mu θ : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) (u : PeriodicVecH1) :
    twistedTotalEnergy A lam mu θ Ψ₀ u =
      2 * latticeIntralayerEnergy (twistedRefMatrix A) lam mu u +
        twistedInterlayerEnergy A θ Ψ₀ ((2 : ℝ) • u) :=
  rfl

private lemma periodicBoxMeasure_two_one_eq_volume :
    UnitAddTorus.periodicBoxMeasure 2 1 = volume := by
  rw [UnitAddTorus.periodicBoxMeasure_def, one_pow, ENNReal.ofReal_one, one_smul]

private lemma lp_zero_ae_volume
    (f : MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)) (hf : f = 0) :
    (f : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] 0 := by
  rw [hf, ← periodicBoxMeasure_two_one_eq_volume]
  exact Lp.coeFn_zero ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1)

/-- Evaluation of `twistedInterlayerEnergy` at zero displacement `v = 0`. -/
theorem twistedInterlayerEnergy_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) :
    twistedInterlayerEnergy A θ Ψ₀ 0 =
      (|A.det| / (4 * Real.sin (θ / 2) ^ 2)) *
        ∫ z : UnitAddTorus (Fin 2), torusPotential (twistedRefMatrix A) Ψ₀ z := by
  rw [twistedInterlayerEnergy_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [lp_zero_ae_volume (0 : PeriodicVecH1).fst.val rfl,
    lp_zero_ae_volume (0 : PeriodicVecH1).snd.val rfl] with z hz0 hz1
  simp only [Pi.zero_apply] at hz0 hz1
  have hvec : ![((0 : PeriodicVecH1).fst.val z), ((0 : PeriodicVecH1).snd.val z)] = 0 := by
    ext i; fin_cases i <;> assumption
  simp only [hvec, Matrix.mulVec_zero, Pi.zero_apply, AddCircle.coe_zero]
  have hzsub : z - (fun _ : Fin 2 ↦ (0 : UnitAddCircle)) = z := sub_zero z
  rw [hzsub]; ring

/-- Evaluation of `twistedTotalEnergy` at zero displacement `u = 0`. -/
theorem twistedTotalEnergy_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (lam mu θ : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) :
    twistedTotalEnergy A lam mu θ Ψ₀ 0 =
      (|A.det| / (4 * Real.sin (θ / 2) ^ 2)) *
        ∫ z : UnitAddTorus (Fin 2), torusPotential (twistedRefMatrix A) Ψ₀ z := by
  rw [twistedTotalEnergy_def, smul_zero, twistedInterlayerEnergy_zero,
    latticeIntralayerEnergy_def, latticeDiv_def]
  have hgrad0 : ∀ i j : Fin 2, latticeGradEntry (twistedRefMatrix A) 0 i j = 0 := by
    intro i j; rw [latticeGradEntry_def]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hcomp : (if i = 0 then (0 : PeriodicVecH1).fst else (0 : PeriodicVecH1).snd) = 0 := by
      split_ifs <;> rfl
    rw [hcomp, map_zero, smul_zero]
  have hstrain0 : ∀ i j : Fin 2, latticeStrainEntry (twistedRefMatrix A) 0 i j = 0 := by
    intro i j; rw [latticeStrainEntry_def, hgrad0 i j, hgrad0 j i, add_zero, smul_zero]
  simp [hgrad0, hstrain0]

private def twistedShiftVec (A : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ)
    (v : PeriodicVecH1) (z : UnitAddTorus (Fin 2)) : UnitAddTorus (Fin 2) :=
  z - fun i ↦ (((twistedRefMatrix A)⁻¹ * (rotNegHalfPi * rot2D φ)).mulVec
    ![v.fst.val z, v.snd.val z] i : UnitAddCircle)

private def twistedInterlayerIntegrand (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) (v : PeriodicVecH1) (z : UnitAddTorus (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (torusPotential (twistedRefMatrix A) Ψ₀ (twistedShiftVec A (θ / 2) v z) +
    torusPotential (twistedRefMatrix A) Ψ₀ (twistedShiftVec A (-θ / 2) v z))

private lemma twistedInterlayerEnergy_eq_integral (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ)
    (Ψ₀ : (Fin 2 → ℝ) → ℝ) (v : PeriodicVecH1) :
    twistedInterlayerEnergy A θ Ψ₀ v =
      (|A.det| / (4 * Real.sin (θ / 2) ^ 2)) *
        ∫ z : UnitAddTorus (Fin 2), twistedInterlayerIntegrand A θ Ψ₀ v z := rfl

private lemma abs_twistedInterlayerIntegrand_le (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ w : UnitAddTorus (Fin 2), |torusPotential (twistedRefMatrix A) Ψ₀ w| ≤ M)
    (v : PeriodicVecH1) (z : UnitAddTorus (Fin 2)) :
    |twistedInterlayerIntegrand A θ Ψ₀ v z| ≤ M := by
  rw [twistedInterlayerIntegrand, abs_mul, abs_of_nonneg (by norm_num)]
  linarith [abs_add_le (torusPotential (twistedRefMatrix A) Ψ₀ (twistedShiftVec A (θ / 2) v z))
    (torusPotential (twistedRefMatrix A) Ψ₀ (twistedShiftVec A (-θ / 2) v z)),
    hM (twistedShiftVec A (θ / 2) v z), hM (twistedShiftVec A (-θ / 2) v z)]

private lemma integrable_twistedInterlayerIntegrand (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀)
    (hper : IsLatticePeriodic (twistedRefMatrix A) Ψ₀) (v : PeriodicVecH1) :
    Integrable (twistedInterlayerIntegrand A θ Ψ₀ v) volume := by
  let A₀ := twistedRefMatrix A
  have hcont_pot := continuous_torusPotential A₀ hcont hper
  obtain ⟨M, hM⟩ := bounded_torusPotential A₀ hcont hper
  have hfst : AEStronglyMeasurable (v.fst.val : UnitAddTorus (Fin 2) → ℝ) volume := by
    simpa only [periodicBoxMeasure_two_one_eq_volume] using
      MeasureTheory.Lp.aestronglyMeasurable v.fst.val
  have hsnd : AEStronglyMeasurable (v.snd.val : UnitAddTorus (Fin 2) → ℝ) volume := by
    simpa only [periodicBoxMeasure_two_one_eq_volume] using
      MeasureTheory.Lp.aestronglyMeasurable v.snd.val
  have hterm : ∀ φ : ℝ, AEStronglyMeasurable (fun z : UnitAddTorus (Fin 2) ↦
      torusPotential A₀ Ψ₀ (twistedShiftVec A φ v z)) volume := by
    intro φ
    let L : (ℝ × ℝ) → UnitAddTorus (Fin 2) := fun p i ↦
      ((A₀⁻¹ * (rotNegHalfPi * rot2D φ)).mulVec ![p.1, p.2] i : UnitAddCircle)
    have hL : Continuous L := by
      refine continuous_pi fun i ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp ?_
      simp only [Matrix.mulVec_eq_sum, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply,
        Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      fun_prop
    exact (hcont_pot.measurable.comp_aemeasurable
      (aemeasurable_id.sub
        (hL.measurable.comp_aemeasurable (hfst.prodMk hsnd).aemeasurable))).aestronglyMeasurable
  refine Integrable.of_bound
    (((hterm (θ / 2)).add (hterm (-θ / 2))).const_mul (1 / 2 : ℝ)) M
    (Eventually.of_forall fun z ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_twistedInterlayerIntegrand_le A θ hM v z

/-- Global minimum lower bound on `twistedInterlayerEnergy`:
$\frac{|\det A|}{4 \sin^2(\theta / 2)} \inf \Psi_0 \le
\mathcal{E}^\theta_{\mathrm{inter}}[\mathbf{v}]$. -/
theorem twistedInterlayerEnergy_ge_min (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (θ : ℝ) (hsin : Real.sin (θ / 2) ≠ 0) {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀)
    (hper : IsLatticePeriodic (twistedRefMatrix A) Ψ₀) (v : PeriodicVecH1) :
    (|A.det| / (4 * Real.sin (θ / 2) ^ 2)) * sInf (Set.range Ψ₀) ≤
      twistedInterlayerEnergy A θ Ψ₀ v := by
  let A₀ := twistedRefMatrix A
  have hA₀ : A₀.det ≠ 0 := det_twistedRefMatrix_ne_zero hA
  have hpref : 0 ≤ |A.det| / (4 * Real.sin (θ / 2) ^ 2) :=
    div_nonneg (abs_nonneg _) (mul_pos (by norm_num) (sq_pos_of_ne_zero hsin)).le
  have hint_le : sInf (Set.range Ψ₀) ≤ ∫ z : UnitAddTorus (Fin 2),
      twistedInterlayerIntegrand A θ Ψ₀ v z := by
    have hconst : ∫ _ : UnitAddTorus (Fin 2), sInf (Set.range Ψ₀) = sInf (Set.range Ψ₀) := by
      rw [integral_const, MeasureTheory.probReal_univ, one_smul]
    rw [← hconst]
    refine integral_mono (integrable_const _)
      (integrable_twistedInterlayerIntegrand A θ hcont hper v) fun z ↦ ?_
    have h1 := sInf_range_le_torusPotential A₀ hA₀ hcont hper (twistedShiftVec A (θ / 2) v z)
    have h2 := sInf_range_le_torusPotential A₀ hA₀ hcont hper (twistedShiftVec A (-θ / 2) v z)
    rw [twistedInterlayerIntegrand]; linarith
  rw [twistedInterlayerEnergy_eq_integral]
  exact mul_le_mul_of_nonneg_left hint_le hpref

end RescaledEnergy

/-! ### 3. Weak Sequential Lower Semicontinuity, Direct Method, and Theorem `thm:est` -/

section DirectMethodAndEstimate

private def latticeGradEntryLM (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    PeriodicVecH1 →ₗ[ℝ] MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) where
  toFun u := latticeGradEntry A₀ u i j
  map_add' u v := latticeGradEntry_add A₀ u v i j
  map_smul' c u := latticeGradEntry_smul A₀ c u i j

private def latticeDivLM (A₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    PeriodicVecH1 →ₗ[ℝ] MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) :=
  latticeGradEntryLM A₀ 0 0 + latticeGradEntryLM A₀ 1 1

private lemma convexOn_norm_sq_linearMap {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →ₗ[ℝ] F) : ConvexOn ℝ Set.univ (fun u ↦ ‖L u‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have htri : ‖L (a • u + b • v)‖ ≤ a * ‖L u‖ + b * ‖L v‖ := by
    rw [map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : ‖L (a • u + b • v)‖ ^ 2 ≤ (a * ‖L u‖ + b * ‖L v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : (a * ‖L u‖ + b * ‖L v‖) ^ 2 ≤ a * ‖L u‖ ^ 2 + b * ‖L v‖ ^ 2 := by
    have hb_nn : 0 ≤ 1 - a := by linarith
    rw [show b = 1 - a by linarith]
    nlinarith [sq_nonneg (‖L u‖ - ‖L v‖), mul_nonneg ha hb_nn]
  exact hsq.trans hdiff

private lemma continuous_latticeGradEntry (A₀ : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    Continuous (fun u : PeriodicVecH1 ↦ latticeGradEntry A₀ u i j) := by
  simp only [latticeGradEntry_def, Fin.sum_univ_two]
  have hcomp : Continuous (fun u : PeriodicVecH1 ↦ if i = 0 then u.fst else u.snd) := by
    fin_cases i
    · exact (WithLp.fstL 2 ℝ (UnitAddTorus.PeriodicSobolev 2 1 1)
        (UnitAddTorus.PeriodicSobolev 2 1 1)).continuous
    · exact (WithLp.sndL 2 ℝ (UnitAddTorus.PeriodicSobolev 2 1 1)
        (UnitAddTorus.PeriodicSobolev 2 1 1)).continuous
  let d0 : UnitAddTorus.PeriodicSobolev 2 1 1 →L[ℝ]
      MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) := periodicPartialDeriv 0
  let d1 : UnitAddTorus.PeriodicSobolev 2 1 1 →L[ℝ]
      MeasureTheory.Lp ℝ 2 (UnitAddTorus.periodicBoxMeasure 2 1) := periodicPartialDeriv 1
  exact ((d0.continuous.comp hcomp).const_smul (A₀⁻¹ 0 j)).add
    ((d1.continuous.comp hcomp).const_smul (A₀⁻¹ 1 j))

/-- Norm continuity of `u ↦ 2 * latticeIntralayerEnergy A₀ lam mu u` on `PeriodicVecH1`. -/
theorem continuous_two_mul_latticeIntralayerEnergy (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (lam mu : ℝ) :
    Continuous (fun u : PeriodicVecH1 ↦ 2 * latticeIntralayerEnergy A₀ lam mu u) := by
  have hdiv : Continuous (fun u : PeriodicVecH1 ↦ ‖latticeDiv A₀ u‖ ^ 2) :=
    ((continuous_latticeGradEntry A₀ 0 0).add (continuous_latticeGradEntry A₀ 1 1)).norm.pow 2
  have hstrain : ∀ i j : Fin 2,
      Continuous (fun u : PeriodicVecH1 ↦ ‖latticeStrainEntry A₀ u i j‖ ^ 2) := fun i j ↦
    (((continuous_latticeGradEntry A₀ i j).add
      (continuous_latticeGradEntry A₀ j i)).const_smul (1 / 2 : ℝ)).norm.pow 2
  simp only [latticeIntralayerEnergy_def, Fin.sum_univ_two]
  exact Continuous.mul continuous_const (Continuous.mul continuous_const
    ((hdiv.const_mul (lam / 2)).add (Continuous.mul continuous_const
      (((hstrain 0 0).add (hstrain 0 1)).add ((hstrain 1 0).add (hstrain 1 1))))))

/-- Global convexity of `u ↦ 2 * latticeIntralayerEnergy A₀ lam mu u` on `PeriodicVecH1`. -/
theorem convexOn_two_mul_latticeIntralayerEnergy (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {lam mu : ℝ} (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) :
    ConvexOn ℝ Set.univ (fun u : PeriodicVecH1 ↦ 2 * latticeIntralayerEnergy A₀ lam mu u) := by
  have hfun : (fun u : PeriodicVecH1 ↦ 2 * latticeIntralayerEnergy A₀ lam mu u) =
      fun u : PeriodicVecH1 ↦ |A₀.det| * ((lam + mu) * ‖latticeDivLM A₀ u‖ ^ 2 +
        mu * ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeGradEntryLM A₀ i j u‖ ^ 2) := by
    ext u; exact two_mul_latticeIntralayerEnergy_eq A₀ lam mu u
  rw [hfun]
  have hdiv : ConvexOn ℝ Set.univ
      (fun u : PeriodicVecH1 ↦ (lam + mu) * ‖latticeDivLM A₀ u‖ ^ 2) :=
    (convexOn_norm_sq_linearMap (latticeDivLM A₀)).smul hlam
  have hgrad : ConvexOn ℝ Set.univ (fun u : PeriodicVecH1 ↦
      mu * ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeGradEntryLM A₀ i j u‖ ^ 2) := by
    have h00 := convexOn_norm_sq_linearMap (latticeGradEntryLM A₀ 0 0)
    have h01 := convexOn_norm_sq_linearMap (latticeGradEntryLM A₀ 0 1)
    have h10 := convexOn_norm_sq_linearMap (latticeGradEntryLM A₀ 1 0)
    have h11 := convexOn_norm_sq_linearMap (latticeGradEntryLM A₀ 1 1)
    have hsum : ConvexOn ℝ Set.univ (fun u : PeriodicVecH1 ↦
        ∑ i : Fin 2, ∑ j : Fin 2, ‖latticeGradEntryLM A₀ i j u‖ ^ 2) := by
      simp only [Fin.sum_univ_two]; exact (h00.add h01).add (h10.add h11)
    exact hsum.smul hmu.le
  exact (hdiv.add hgrad).smul (abs_nonneg _)

/-- Sequential weak lower semicontinuity of the rescaled intralayer elastic energy. -/
theorem isWeakSeqLowerSemicontinuous_latticeIntralayerEnergy (A₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {lam mu : ℝ} (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u : PeriodicVecH1 ↦ ((2 * latticeIntralayerEnergy A₀ lam mu u : ℝ) : EReal)) := by
  have hlsc : LowerSemicontinuousOn
      (fun u : PeriodicVecH1 ↦ 2 * latticeIntralayerEnergy A₀ lam mu u) Set.univ :=
    (continuous_two_mul_latticeIntralayerEnergy A₀ lam mu).lowerSemicontinuous.lowerSemicontinuousOn
      Set.univ
  exact TauCeti.isWeakSeqLowerSemicontinuousOn_univ.mp <|
    (convexOn_two_mul_latticeIntralayerEnergy A₀ hmu hlam).isWeakSeqLowerSemicontinuousOn_coe
      isClosed_univ hlsc

private lemma tendsto_lp_of_tendsto_toWeakSpace {u : ℕ → PeriodicVecH1} {uStar : PeriodicVecH1}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ PeriodicVecH1 (u n)) atTop
      (𝓝 (toWeakSpace ℝ PeriodicVecH1 uStar))) :
    Tendsto (fun n ↦ (u n).fst.val) atTop (𝓝 uStar.fst.val) ∧
      Tendsto (fun n ↦ (u n).snd.val) atTop (𝓝 uStar.snd.val) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hweak.isBounded_range_of_toWeakSpace
  have hcomp : IsCompact (closure (UnitAddTorus.PeriodicSobolev.toLower (d := 2) (L := 1)
      zero_le_one '' closedBall 0 M)) :=
    (UnitAddTorus.PeriodicSobolev.isCompactOperator_toLower
      zero_lt_one).isCompact_closure_image_closedBall M
  have hproj : ∀ (P : PeriodicVecH1 →L[ℝ] UnitAddTorus.PeriodicSobolev 2 1 1),
      (∀ v : PeriodicVecH1, ‖P v‖ ≤ ‖v‖) →
      Tendsto (fun n ↦ (P (u n)).val) atTop (𝓝 (P uStar).val) := by
    intro P hP
    let T := (UnitAddTorus.PeriodicSobolev.toLower zero_le_one).comp P
    have hweak_T : Tendsto (fun n ↦ toWeakSpace ℝ (UnitAddTorus.PeriodicSobolev 2 1 0) (T (u n)))
        atTop (𝓝 (toWeakSpace ℝ (UnitAddTorus.PeriodicSobolev 2 1 0) (T uStar))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f; exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak) (f.comp T)
    have hmem : ∀ n, T (u n) ∈ closure (UnitAddTorus.PeriodicSobolev.toLower (d := 2) (L := 1)
        zero_le_one '' closedBall 0 M) := fun n ↦
      subset_closure ⟨P (u n), mem_closedBall_zero_iff.2
        ((hP (u n)).trans (hM (u n) (mem_range_self n))), rfl⟩
    have hstrong := TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hcomp
      (Eventually.of_forall hmem) hweak_T
    rw [Metric.tendsto_atTop] at hstrong ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hstrong ε hε; refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [dist_eq_norm, ← map_sub] at hdist
    dsimp only [T, ContinuousLinearMap.comp_apply] at hdist
    rw [UnitAddTorus.PeriodicSobolev.norm_zero_order, UnitAddTorus.PeriodicSobolev.toL2_apply,
      UnitAddTorus.PeriodicSobolev.val_toLower, map_sub, UnitAddTorus.PeriodicSobolev.val_sub,
      ← dist_eq_norm] at hdist
    exact hdist
  refine ⟨hproj (WithLp.fstL 2 ℝ _ _) fun v ↦ ?_, hproj (WithLp.sndL 2 ℝ _ _) fun v ↦ ?_⟩
  · rw [WithLp.fstL_apply]
    have hsq : ‖v.fst‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [norm_nonneg v.fst, norm_nonneg v]
  · rw [WithLp.sndL_apply]
    have hsq : ‖v.snd‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
    nlinarith [norm_nonneg v.snd, norm_nonneg v]

private lemma two_smul_proj_val_ae (P : PeriodicVecH1 →L[ℝ] UnitAddTorus.PeriodicSobolev 2 1 1)
    (v : PeriodicVecH1) :
    ((P ((2 : ℝ) • v)).val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume]
      fun z ↦ (2 : ℝ) * (P v).val z := by
  have h : (P ((2 : ℝ) • v)).val = (2 : ℝ) • (P v).val := by
    rw [P.map_smul, UnitAddTorus.PeriodicSobolev.val_smul]
  rw [h, ← periodicBoxMeasure_two_one_eq_volume]
  exact Lp.coeFn_smul (2 : ℝ) (P v).val

private lemma two_smul_fst_val_ae (v : PeriodicVecH1) :
    (((2 : ℝ) • v).fst.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume]
      fun z ↦ (2 : ℝ) * v.fst.val z :=
  two_smul_proj_val_ae (WithLp.fstL 2 ℝ _ _) v

private lemma two_smul_snd_val_ae (v : PeriodicVecH1) :
    (((2 : ℝ) • v).snd.val : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume]
      fun z ↦ (2 : ℝ) * v.snd.val z :=
  two_smul_proj_val_ae (WithLp.sndL 2 ℝ _ _) v

/-- Sequential weak continuity of the rescaled interlayer energy. -/
theorem tendsto_twistedInterlayerEnergy_of_weak_tendsto (A : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀)
    (hper : IsLatticePeriodic (twistedRefMatrix A) Ψ₀)
    {u : ℕ → PeriodicVecH1} {uStar : PeriodicVecH1}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ PeriodicVecH1 (u n)) atTop
      (𝓝 (toWeakSpace ℝ PeriodicVecH1 uStar))) :
    Tendsto (fun n ↦ twistedInterlayerEnergy A θ Ψ₀ ((2 : ℝ) • u n)) atTop
      (𝓝 (twistedInterlayerEnergy A θ Ψ₀ ((2 : ℝ) • uStar))) := by
  let A₀ := twistedRefMatrix A
  have hcont_pot := continuous_torusPotential A₀ hcont hper
  obtain ⟨M, hM⟩ := bounded_torusPotential A₀ hcont hper
  obtain ⟨hfst_L2, hsnd_L2⟩ := tendsto_lp_of_tendsto_toWeakSpace hweak
  have hint_tendsto : Tendsto (fun n ↦ ∫ z : UnitAddTorus (Fin 2),
      twistedInterlayerIntegrand A θ Ψ₀ ((2 : ℝ) • u n) z) atTop
      (𝓝 (∫ z : UnitAddTorus (Fin 2),
        twistedInterlayerIntegrand A θ Ψ₀ ((2 : ℝ) • uStar) z)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨τ₁, hτ₁_mono, hτ₁⟩ :=
      (tendstoInMeasure_of_tendsto_Lp (hfst_L2.comp hν)).exists_seq_tendsto_ae
    obtain ⟨τ₂, hτ₂_mono, hτ₂⟩ :=
      (tendstoInMeasure_of_tendsto_Lp
        ((hsnd_L2.comp hν).comp hτ₁_mono.tendsto_atTop)).exists_seq_tendsto_ae
    let σ : ℕ → ℕ := fun r ↦ τ₁ (τ₂ r)
    have hfst_ae : ∀ᵐ z : UnitAddTorus (Fin 2),
        Tendsto (fun r ↦ (u (ν (σ r))).fst.val z) atTop (𝓝 (uStar.fst.val z)) := by
      rw [← periodicBoxMeasure_two_one_eq_volume]
      filter_upwards [hτ₁] with z hz; exact hz.comp hτ₂_mono.tendsto_atTop
    have hsnd_ae : ∀ᵐ z : UnitAddTorus (Fin 2),
        Tendsto (fun r ↦ (u (ν (σ r))).snd.val z) atTop (𝓝 (uStar.snd.val z)) := by
      rw [← periodicBoxMeasure_two_one_eq_volume]; exact hτ₂
    have hF_ae : ∀ᵐ z : UnitAddTorus (Fin 2),
        Tendsto (fun r ↦ twistedInterlayerIntegrand A θ Ψ₀ ((2 : ℝ) • u (ν (σ r))) z) atTop
          (𝓝 (twistedInterlayerIntegrand A θ Ψ₀ ((2 : ℝ) • uStar) z)) := by
      filter_upwards [hfst_ae, hsnd_ae,
        ae_all_iff.mpr (fun r ↦ two_smul_fst_val_ae (u (ν (σ r)))),
        ae_all_iff.mpr (fun r ↦ two_smul_snd_val_ae (u (ν (σ r)))),
        two_smul_fst_val_ae uStar, two_smul_snd_val_ae uStar] with z hz1 hz2 hsf1 hsf2 hst1 hst2
      have hterm_lim : ∀ φ : ℝ, Tendsto (fun r ↦ torusPotential A₀ Ψ₀
          (z - fun i ↦ ((A₀⁻¹ * (rotNegHalfPi * rot2D φ)).mulVec
            ![((2 : ℝ) • u (ν (σ r))).fst.val z, ((2 : ℝ) • u (ν (σ r))).snd.val z] i :
            UnitAddCircle))) atTop
          (𝓝 (torusPotential A₀ Ψ₀
            (z - fun i ↦ ((A₀⁻¹ * (rotNegHalfPi * rot2D φ)).mulVec
              ![((2 : ℝ) • uStar).fst.val z, ((2 : ℝ) • uStar).snd.val z] i :
              UnitAddCircle)))) := by
        intro φ
        let g : (ℝ × ℝ) → ℝ := fun p ↦ torusPotential A₀ Ψ₀
          (z - fun i ↦ ((A₀⁻¹ * (rotNegHalfPi * rot2D φ)).mulVec ![p.1, p.2] i : UnitAddCircle))
        have hg_cont : Continuous g := by
          refine hcont_pot.comp (continuous_const.sub (continuous_pi fun i ↦ ?_))
          refine (AddCircle.continuous_mk' (1 : ℝ)).comp ?_
          simp only [Matrix.mulVec_eq_sum, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply,
            Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          fun_prop
        have hg_lim := (hg_cont.tendsto (2 * uStar.fst.val z, 2 * uStar.snd.val z)).comp
          ((hz1.const_mul 2).prodMk_nhds (hz2.const_mul 2))
        simp only [g, ← hst1, ← hst2] at hg_lim
        exact hg_lim.congr fun r ↦ by simp only [Function.comp_apply, ← hsf1 r, ← hsf2 r]
      exact ((hterm_lim (θ / 2)).add (hterm_lim (-θ / 2))).const_mul (1 / 2 : ℝ)
    exact ⟨σ, tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun r ↦ (integrable_twistedInterlayerIntegrand A θ hcont hper ((2 : ℝ) • u (ν (σ r)))).1)
      (integrable_const M)
      (fun r ↦ Eventually.of_forall fun z ↦ by
        simpa only [Real.norm_eq_abs] using
          abs_twistedInterlayerIntegrand_le A θ hM ((2 : ℝ) • u (ν (σ r))) z)
      hF_ae⟩
  simp_rw [twistedInterlayerEnergy_eq_integral]
  exact hint_tendsto.const_mul (|A.det| / (4 * Real.sin (θ / 2) ^ 2))

/-- Sequential weak lower semicontinuity of `twistedTotalEnergy`. -/
theorem isWeakSeqLowerSemicontinuous_twistedTotalEnergy (A : Matrix (Fin 2) (Fin 2) ℝ)
    {lam mu : ℝ} (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) (θ : ℝ)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀)
    (hper : IsLatticePeriodic (twistedRefMatrix A) Ψ₀) :
    TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u : PeriodicVecH1 ↦ ((twistedTotalEnergy A lam mu θ Ψ₀ u : ℝ) : EReal)) := by
  have hintra := isWeakSeqLowerSemicontinuous_latticeIntralayerEnergy (twistedRefMatrix A) hmu hlam
  have hinter : TauCeti.IsWeakSeqLowerSemicontinuous
      (fun u : PeriodicVecH1 ↦
        ((twistedInterlayerEnergy A θ Ψ₀ ((2 : ℝ) • u) : ℝ) : EReal)) := by
    rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]
    intro uStar u hweak
    exact ((continuous_coe_real_ereal.tendsto _).comp
      (tendsto_twistedInterlayerEnergy_of_weak_tendsto A θ hcont hper hweak)).liminf_eq.ge
  simpa only [twistedTotalEnergy_def, EReal.coe_add] using hintra.add hinter

/-- Direct-method existence of a global minimizer $\mathbf{u}^* \in W^{1,2}_0(\Gamma_0)$ of
$\mathcal{E}_0^\theta$ for any continuous $A_0$-periodic stacking fault potential $\Psi_0$. -/
theorem exists_twistedBilayerMinimizer (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu θ : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) (hsin : Real.sin (θ / 2) ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀)
    (hper : IsLatticePeriodic (twistedRefMatrix A) Ψ₀) :
    ∃ u_star ∈ PeriodicVecZeroMeanH1,
      IsMinOn (twistedTotalEnergy A lam mu θ Ψ₀)
        (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) u_star := by
  let C : Set PeriodicVecH1 := PeriodicVecZeroMeanH1
  let φ : PeriodicVecH1 → EReal := fun u ↦ (twistedTotalEnergy A lam mu θ Ψ₀ u : EReal)
  obtain ⟨c, hc, hcoerc_intra⟩ := exists_coercive_latticeIntralayerEnergy A hA lam mu hmu hlam
  let β : ℝ := -((|A.det| / (4 * Real.sin (θ / 2) ^ 2)) * sInf (Set.range Ψ₀))
  have hcoerc : TauCeti.IsNormCoerciveOn φ C := by
    refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (β := β) hc (by norm_num : (1 : ℝ) ≤ 2)
      fun u hu ↦ EReal.coe_le_coe_iff.mpr ?_
    have hi1 : c * ‖u‖ ^ 2 ≤ 2 * latticeIntralayerEnergy (twistedRefMatrix A) lam mu u := by
      rw [twistedRefMatrix_eq_matrix A]; exact hcoerc_intra hu
    have hi2 : -β ≤ twistedInterlayerEnergy A θ Ψ₀ ((2 : ℝ) • u) := by
      simpa only [β, neg_neg] using
        twistedInterlayerEnergy_ge_min A hA θ hsin hcont hper ((2 : ℝ) • u)
    rw [Real.rpow_two, twistedTotalEnergy_def]; linarith
  obtain ⟨u_star, hu_mem, hmin, -⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
      ⟨0, PeriodicVecZeroMeanH1.zero_mem⟩
      (isClosed_periodicVecZeroMeanH1.isWeakSeqClosed_of_convex PeriodicVecZeroMeanH1.convex)
      ((isWeakSeqLowerSemicontinuous_twistedTotalEnergy A hmu hlam θ hcont
        hper).isWeakSeqLowerSemicontinuousOn C)
      (Or.inr hcoerc)
  exact ⟨u_star, hu_mem, isMinOn_iff.mpr fun v hv ↦
    EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin v hv)⟩

/-- Direct-method existence of a global minimizer $\mathbf{u}^* \in W^{1,2}_0(\Gamma_0)$ of
$\mathcal{E}_0^\theta$ for any $C^2$ $A_0$-periodic stacking fault potential $\Psi_0$. -/
theorem exists_twistedBilayerMinimizer_of_contDiff (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu θ : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) (hsin : Real.sin (θ / 2) ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hΨ₀ : ContDiff ℝ 2 Ψ₀)
    (hper : IsLatticePeriodic (twistedRefMatrix A) Ψ₀) :
    ∃ u_star ∈ PeriodicVecZeroMeanH1,
      IsMinOn (twistedTotalEnergy A lam mu θ Ψ₀)
        (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) u_star :=
  exists_twistedBilayerMinimizer A hA lam mu θ hmu hlam hsin hΨ₀.continuous hper

/-- **Inverse-sine Sobolev norm estimate** for any mean-zero periodic minimizer
$\mathbf{u}^* \in W^{1,2}_0(\Gamma_0)$ of $\mathcal{E}_0^\theta$. -/
theorem twistedBilayerMinimizer_norm_le (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu θ : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) (hsin : Real.sin (θ / 2) ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hcont : Continuous Ψ₀)
    (hper : IsLatticePeriodic (twistedRefMatrix A) Ψ₀)
    {u_star : PeriodicVecH1} (hu_mem : u_star ∈ PeriodicVecZeroMeanH1)
    (hu_min : IsMinOn (twistedTotalEnergy A lam mu θ Ψ₀)
      (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) u_star) :
    latticeH1Norm (twistedRefMatrix A) u_star ≤
      (2 * |Real.sin (θ / 2)|)⁻¹ *
        Real.sqrt ((mu * kornPoincareConst A)⁻¹ *
          (|A.det| * ∫ z : UnitAddTorus (Fin 2),
            (torusPotential (twistedRefMatrix A) Ψ₀ z - sInf (Set.range Ψ₀)))) := by
  let A₀ := twistedRefMatrix A
  let s : ℝ := Real.sin (θ / 2)
  let c_min : ℝ := sInf (Set.range Ψ₀)
  let I_diff : ℝ := ∫ z : UnitAddTorus (Fin 2), (torusPotential A₀ Ψ₀ z - c_min)
  have hint_pot : Integrable (torusPotential A₀ Ψ₀) volume :=
    (continuous_torusPotential A₀ hcont hper).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI_diff_eq : I_diff = (∫ z : UnitAddTorus (Fin 2), torusPotential A₀ Ψ₀ z) - c_min := by
    rw [show I_diff = ∫ z : UnitAddTorus (Fin 2), (torusPotential A₀ Ψ₀ z - c_min) from rfl,
      integral_sub hint_pot (integrable_const c_min), integral_const,
      MeasureTheory.probReal_univ, one_smul]
  have hI_diff_nonneg : 0 ≤ I_diff := integral_nonneg fun z ↦
    sub_nonneg.2 (sInf_range_le_torusPotential A₀ (det_twistedRefMatrix_ne_zero hA) hcont hper z)
  have henergy_le : twistedTotalEnergy A lam mu θ Ψ₀ u_star ≤
      twistedTotalEnergy A lam mu θ Ψ₀ 0 :=
    isMinOn_iff.mp hu_min 0 PeriodicVecZeroMeanH1.zero_mem
  have hinter_ge := twistedInterlayerEnergy_ge_min A hA θ hsin hcont hper ((2 : ℝ) • u_star)
  have hintra_le : 2 * latticeIntralayerEnergy A₀ lam mu u_star ≤
      (|A.det| / (4 * s ^ 2)) * I_diff := by
    rw [twistedTotalEnergy_zero A lam mu θ Ψ₀, twistedTotalEnergy_def] at henergy_le
    rw [hI_diff_eq]; linarith
  have hkp : mu * kornPoincareConst A * latticeH1NormSq A₀ u_star ≤
      2 * latticeIntralayerEnergy A₀ lam mu u_star := by
    rw [show A₀ = !![0, 1; -1, 0] * A from twistedRefMatrix_eq_matrix A]
    exact lattice_korn_poincare A hA lam mu hmu hlam hu_mem
  have hmuC_pos : 0 < mu * kornPoincareConst A := mul_pos hmu (kornPoincareConst_pos A)
  let R : ℝ := (mu * kornPoincareConst A)⁻¹ * (|A.det| * I_diff)
  have hR_nonneg : 0 ≤ R :=
    mul_nonneg (inv_nonneg.2 hmuC_pos.le) (mul_nonneg (abs_nonneg _) hI_diff_nonneg)
  have hnorm_sq_le : latticeH1NormSq A₀ u_star ≤ ((2 * |s|)⁻¹ * Real.sqrt R) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hkp.trans hintra_le) (inv_nonneg.2 hmuC_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hmuC_pos.ne', one_mul] at h1
    refine h1.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt hR_nonneg, inv_pow, mul_pow, sq_abs]; dsimp only [R]; ring
  rw [latticeH1Norm_def]
  exact (Real.sqrt_le_sqrt hnorm_sq_le).trans_eq
    (Real.sqrt_sq (mul_nonneg (inv_nonneg.2 (by positivity)) (Real.sqrt_nonneg R)))

/-- Combined existence and inverse-sine $W^{1,2}(\Gamma_0)$ norm bound for minimizers of
$\mathcal{E}_0^\theta$ with $C^2$ potential. -/
theorem exists_twistedBilayerMinimizer_and_norm_le
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu θ : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) (hsin : Real.sin (θ / 2) ≠ 0)
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hΨ₀ : ContDiff ℝ 2 Ψ₀)
    (hper : IsLatticePeriodic (twistedRefMatrix A) Ψ₀) :
    ∃ u_star ∈ PeriodicVecZeroMeanH1,
      IsMinOn (twistedTotalEnergy A lam mu θ Ψ₀)
        (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) u_star ∧
      latticeH1Norm (twistedRefMatrix A) u_star ≤
        (2 * |Real.sin (θ / 2)|)⁻¹ *
          Real.sqrt ((mu * kornPoincareConst A)⁻¹ *
            (|A.det| * ∫ z : UnitAddTorus (Fin 2),
              (torusPotential (twistedRefMatrix A) Ψ₀ z - sInf (Set.range Ψ₀)))) := by
  obtain ⟨u_star, hu_mem, hu_min⟩ :=
    exists_twistedBilayerMinimizer_of_contDiff A hA lam mu θ hmu hlam hsin hΨ₀ hper
  exact ⟨u_star, hu_mem, hu_min,
    twistedBilayerMinimizer_norm_le A hA lam mu θ hmu hlam hsin hΨ₀.continuous hper hu_mem hu_min⟩

/-- Corollary without absolute value when $\sin(\theta / 2) > 0$. -/
theorem exists_twistedBilayerMinimizer_and_norm_le_of_sin_pos
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det ≠ 0)
    (lam mu θ : ℝ) (hmu : 0 < mu) (hlam : 0 ≤ lam + mu) (hsin : 0 < Real.sin (θ / 2))
    {Ψ₀ : (Fin 2 → ℝ) → ℝ} (hΨ₀ : ContDiff ℝ 2 Ψ₀)
    (hper : IsLatticePeriodic (twistedRefMatrix A) Ψ₀) :
    ∃ u_star ∈ PeriodicVecZeroMeanH1,
      IsMinOn (twistedTotalEnergy A lam mu θ Ψ₀)
        (PeriodicVecZeroMeanH1 : Set PeriodicVecH1) u_star ∧
      latticeH1Norm (twistedRefMatrix A) u_star ≤
        (2 * Real.sin (θ / 2))⁻¹ *
          Real.sqrt ((mu * kornPoincareConst A)⁻¹ *
            (|A.det| * ∫ z : UnitAddTorus (Fin 2),
              (torusPotential (twistedRefMatrix A) Ψ₀ z - sInf (Set.range Ψ₀)))) := by
  obtain ⟨u_star, hu_mem, hu_min, hbound⟩ :=
    exists_twistedBilayerMinimizer_and_norm_le A hA lam mu θ hmu hlam hsin.ne' hΨ₀ hper
  rw [abs_of_pos hsin] at hbound
  exact ⟨u_star, hu_mem, hu_min, hbound⟩

end DirectMethodAndEstimate

end Papers.arxiv_2211_12274
