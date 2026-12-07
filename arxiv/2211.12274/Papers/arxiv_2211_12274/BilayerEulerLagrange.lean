module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Cazeaux, Drake Clark, Rebecca Engelke,
   Philip Kim, Mitchell Luskin, "Relaxation and domain wall structure of bilayer moire systems",
   arXiv:2211.12274 (v2), https://arxiv.org/abs/2211.12274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12274.BilayerEnergy
public import Papers.arxiv_2211_12274.PeriodicLatticeSobolev
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilayer Euler--Lagrange Equations and Interlayer Symmetry Uniqueness

Formalization of Section 2.5 (Euler--Lagrange variational identities and linear-elasticity
uniqueness $\mathbf{u}_1 = -\mathbf{u}_2$) of Cazeaux, Clark, Engelke, Kim, and Luskin,
"Relaxation and domain wall structure of bilayer moiré systems" (`arXiv:2211.12274v2`),
under standard Lean axioms.

## Main declarations

* `elasticStress2D`, `interlayerForce`: Cauchy stress tensor
  $\sigma(\mathbf{u}) = \lambda (\mathrm{div}\,\mathbf{u}) I + 2\mu\,\varepsilon(\mathbf{u})$
  and nonlinear interlayer forcing $\mathbf{F}_{\mathcal{M}}[\mathbf{v}]$.
* `hasDerivAt_intralayerEnergy`, `hasDerivAt_interlayerMisfitEnergy`,
  `hasDerivAt_bilayerTotalEnergy`, `hasDerivAt_symmBilayerEnergy`: directional Gateaux
  derivatives of the continuum bilayer energy functionals.
* `weak_euler_lagrange_bilayerTotalEnergy`, `weak_euler_lagrange_layer1`,
  `weak_euler_lagrange_layer2`, `weak_euler_lagrange_symmBilayerEnergy`: weak Euler--Lagrange
  variational equations for local minimizers.
* `eq_neg_of_weak_euler_lagrange_sum_periodic`, `latticeStressPairing`,
  `periodicVecZeroMean_eq_neg_of_weak_euler_lagrange`, `eq_neg_of_isLocalMin_bilayerTotalEnergy`,
  `bilayerTotalEnergy_eq_symmBilayerEnergy_of_isLocalMin`: uniqueness $\mathbf{u}_1 =
  -\mathbf{u}_2$ and symmetry energy reduction for local minimizers and weak solutions.

## Source correspondence

* Section 2.5 (Eq. (7)--(8)): `elasticStress2D`, `interlayerForce`,
  `hasDerivAt_interlayerPointwiseEnergy`, `hasDerivAt_bilayerTotalEnergy`,
  `weak_euler_lagrange_bilayerTotalEnergy`, `weak_euler_lagrange_layer1`,
  `weak_euler_lagrange_layer2`, `weak_euler_lagrange_symmBilayerEnergy`,
  `eq_neg_of_weak_euler_lagrange_sum_periodic`,
  `periodicVecZeroMean_eq_neg_of_weak_euler_lagrange`, `eq_neg_of_isLocalMin_bilayerTotalEnergy`,
  `bilayerTotalEnergy_eq_symmBilayerEnergy_of_isLocalMin`.

## Formalization notes

The printed display equation in Section 2.5 (`Revision.tex:306--310`) carries the opposite sign on
the interlayer forcing $\mathbf{F}_{\mathcal{M}}[\mathbf{v}]$ relative to the variational derivative
of Eq. (5)--(6); the strong Euler--Lagrange PDEs are formalized in
`Papers.arxiv_2211_12274.BilayerStrongEL` and an explicit counterexample to the printed sign is
formalized in `Papers.arxiv_2211_12274.BilayerStrongELWitness`. The symmetry conclusion
$\mathbf{u}_1 = -\mathbf{u}_2$ is unaffected.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12274

open MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Cauchy Stress Tensor and Gateaux Derivative of Intralayer Energy -/

private theorem frobInner2D_abs_le (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    |frobInner2D M N| ≤ (1 / 2 : ℝ) * (frobInner2D M M + frobInner2D N N) := by
  have h1 : 0 ≤ frobInner2D M M - 2 * frobInner2D M N + frobInner2D N N := by
    convert frobInner2D_self_nonneg (M - N) using 1
    simp only [frobInner2D_explicit, Matrix.sub_apply]; ring
  have h2 : 0 ≤ frobInner2D M M + 2 * frobInner2D M N + frobInner2D N N := by
    convert frobInner2D_self_nonneg (M + N) using 1
    simp only [frobInner2D_explicit, Matrix.add_apply]; ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem aestronglyMeasurable_of_differentiableAt_on
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {f : (Fin 2 → ℝ) → E} {s : Set (Fin 2 → ℝ)} (hf : ∀ x ∈ s, DifferentiableAt ℝ f x) :
    AEStronglyMeasurable f (volume.restrict s) := by
  let U : Set (Fin 2 → ℝ) := {x | ContinuousAt f x}
  have hU_cont : ContinuousOn f U := fun _ hx ↦ hx.continuousWithinAt
  exact (hU_cont.aestronglyMeasurable (IsGδ.setOfPred_continuousAt f).measurableSet).mono_measure
    (Measure.restrict_mono (fun x hx ↦ (hf x hx).continuousAt) le_rfl)

/-- Isotropic Cauchy stress tensor
$\sigma(\mathbf{u})(\mathbf{x}) = \lambda (\mathrm{div}\, \mathbf{u}(\mathbf{x})) I +
2 \mu \, \varepsilon(\mathbf{u})(\mathbf{x})$. -/
def elasticStress2D (lam mu : ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (lam * div2D u x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * mu) • linearStrain2D u x

/-- Definitional unfolding of `elasticStress2D`. -/
theorem elasticStress2D_def (lam mu : ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    elasticStress2D lam mu u x =
      (lam * div2D u x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * mu) • linearStrain2D u x := by
  rfl

/-- Symmetry of $\sigma(\mathbf{u})(\mathbf{x})$. -/
theorem elasticStress2D_isSymm (lam mu : ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    (elasticStress2D lam mu u x).IsSymm := by
  ext i j
  simp [elasticStress2D_def, Matrix.one_apply, eq_comm, (linearStrain2D_isSymm u x).apply i j]

/-- Frobenius pairing of $\sigma(\mathbf{u})(\mathbf{x})$ with
$\varepsilon(\boldsymbol{\eta})(\mathbf{x})$. -/
theorem frobInner2D_elasticStress2D_linearStrain2D (lam mu : ℝ)
    (u η : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x) =
      lam * div2D u x * div2D η x +
        2 * mu * frobInner2D (linearStrain2D u x) (linearStrain2D η x) := by
  have htr : (linearStrain2D η x).trace = div2D η x := by
    simp [div2D_def, linearStrain2D_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
  rw [elasticStress2D_def, frobInner2D_add_left, frobInner2D_smul_left, frobInner2D_smul_left,
    frobInner2D_one_left, htr, mul_assoc]

/-- Frobenius pairing of $\sigma(\mathbf{u})(\mathbf{x})$ with
$\nabla \boldsymbol{\eta}(\mathbf{x})$ equals
$\sigma(\mathbf{u})(\mathbf{x}) : \varepsilon(\boldsymbol{\eta})(\mathbf{x})$. -/
theorem frobInner2D_elasticStress2D_jacobianMatrix2D (lam mu : ℝ)
    (u η : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    frobInner2D (elasticStress2D lam mu u x) (jacobianMatrix2D η x) =
      frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x) :=
  (frobInner2D_symmStrainMat_right (elasticStress2D_isSymm lam mu u x)
    (jacobianMatrix2D η x)).symm

/-- Quadratic expansion of `intralayerDensity` along $\mathbf{u} + t\boldsymbol{\eta}$. -/
theorem intralayerDensity_add_smul_eq (lam mu : ℝ) {u η : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {x : Fin 2 → ℝ} (hu : DifferentiableAt ℝ u x) (hη : DifferentiableAt ℝ η x) (t : ℝ) :
    intralayerDensity lam mu (u + t • η) x =
      intralayerDensity lam mu u x +
        t * frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x) +
        t ^ 2 * intralayerDensity lam mu η x := by
  have htη : DifferentiableAt ℝ (t • η) x := hη.const_smul t
  rw [intralayerDensity_def, div2D_add hu htη, div2D_smul t hη, linearStrain2D_add hu htη,
    linearStrain2D_smul t hη, frobInner2D_elasticStress2D_linearStrain2D]
  simp only [frobInner2D_explicit, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    intralayerDensity_def]
  ring

/-- Pointwise directional Gateaux derivative of `intralayerDensity` at $t = 0$. -/
theorem hasDerivAt_intralayerPointwiseDensity (lam mu : ℝ) {u η : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {x : Fin 2 → ℝ} (hu : DifferentiableAt ℝ u x) (hη : DifferentiableAt ℝ η x) :
    HasDerivAt (fun t : ℝ ↦ intralayerDensity lam mu (u + t • η) x)
      (frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x)) 0 := by
  have hd1 := ((hasDerivAt_id (0 : ℝ)).mul_const
    (frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x))).const_add
    (intralayerDensity lam mu u x)
  have hd2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (intralayerDensity lam mu η x)
  convert hd1.add hd2 using 1
  · ext t
    dsimp only [Pi.add_apply, id_eq]
    exact intralayerDensity_add_smul_eq lam mu hu hη t
  · simp

private theorem integrableOn_stress_inner_strain {A_M : Matrix (Fin 2) (Fin 2) ℝ}
    {lam mu : ℝ} (hbulk : 0 < lam + mu) (hshear : 0 < mu)
    {u η : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hiu : IntegrableOn (intralayerDensity lam mu u) (unitCell A_M))
    (hiη : IntegrableOn (intralayerDensity lam mu η) (unitCell A_M)) :
    IntegrableOn (fun x ↦ frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x))
      (unitCell A_M) := by
  have hmeas :
      Measurable (fun x ↦ frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x)) := by
    simp_rw [frobInner2D_elasticStress2D_linearStrain2D]
    have hdiv_meas : ∀ w : (Fin 2 → ℝ) → (Fin 2 → ℝ), Measurable (div2D w) := fun w ↦ by
      have h : div2D w = fun x ↦ jacobianMatrix2D w x 0 0 + jacobianMatrix2D w x 1 1 := by
        ext x; simp [div2D_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      rw [h]
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 0 1)).continuous.measurable.comp
        (measurable_fderiv ℝ (fun y ↦ w y 0))).add
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single 1 1)).continuous.measurable.comp
          (measurable_fderiv ℝ (fun y ↦ w y 1)))
    have hls : ∀ (w : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (i j : Fin 2),
        Measurable fun x ↦ linearStrain2D w x i j := fun w i j ↦ by
      simp_rw [linearStrain2D_def, symmStrainMat_apply, jacobianMatrix2D_apply]
      exact (((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.measurable.comp
        (measurable_fderiv ℝ (fun y ↦ w y i))).add
        ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.measurable.comp
          (measurable_fderiv ℝ (fun y ↦ w y j)))).const_mul _
    have hfrob : Measurable fun x ↦ frobInner2D (linearStrain2D u x) (linearStrain2D η x) := by
      simp_rw [frobInner2D_def]
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          by simpa only [Pi.mul_def] using (hls u i j).mul (hls η i j)
    exact (((hdiv_meas u).const_mul lam).mul (hdiv_meas η)).add (hfrob.const_mul (2 * mu))
  refine (hiu.add hiη |>.const_mul (|lam| * (lam + mu)⁻¹ + mu * ((lam + mu)⁻¹ + mu⁻¹))).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hdiv_le : ∀ w : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      (div2D w x) ^ 2 ≤ 2 * (lam + mu)⁻¹ * intralayerDensity lam mu w x := by
    intro w
    rw [intralayerDensity_eq_bulk_shear]
    have h1 : 0 ≤ mu * ((1 / 2 : ℝ) * (linearStrain2D w x 0 0 - linearStrain2D w x 1 1) ^ 2 +
        2 * (linearStrain2D w x 0 1) ^ 2) := by positivity
    have h2 : ((lam + mu) / 2) * (div2D w x) ^ 2 ≤ intralayerDensity lam mu w x := by
      rw [intralayerDensity_eq_bulk_shear]; linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos zero_lt_two (inv_pos.mpr hbulk)).le
    have heq : 2 * (lam + mu)⁻¹ * (((lam + mu) / 2) * (div2D w x) ^ 2) = (div2D w x) ^ 2 := by
      field_simp
    rwa [intralayerDensity_eq_bulk_shear, heq] at h3
  have hfrob_le : ∀ w : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      frobInner2D (linearStrain2D w x) (linearStrain2D w x) ≤
        ((lam + mu)⁻¹ + mu⁻¹) * intralayerDensity lam mu w x := by
    intro w
    have hsymm := ((linearStrain2D_isSymm w x).apply 1 0).symm
    have htr : div2D w x = linearStrain2D w x 0 0 + linearStrain2D w x 1 1 := by
      simp [div2D_def, linearStrain2D_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
    have hshear_le : (1 / 2 : ℝ) * (linearStrain2D w x 0 0 - linearStrain2D w x 1 1) ^ 2 +
        2 * (linearStrain2D w x 0 1) ^ 2 ≤ mu⁻¹ * intralayerDensity lam mu w x := by
      have h1 : 0 ≤ ((lam + mu) / 2) * (div2D w x) ^ 2 := by positivity
      have h2 : mu * ((1 / 2 : ℝ) * (linearStrain2D w x 0 0 - linearStrain2D w x 1 1) ^ 2 +
          2 * (linearStrain2D w x 0 1) ^ 2) ≤ intralayerDensity lam mu w x := by
        rw [intralayerDensity_eq_bulk_shear]; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hshear).le
      have heq : mu⁻¹ * (mu * ((1 / 2 : ℝ) * (linearStrain2D w x 0 0 - linearStrain2D w x 1 1) ^ 2 +
          2 * (linearStrain2D w x 0 1) ^ 2)) =
          (1 / 2 : ℝ) * (linearStrain2D w x 0 0 - linearStrain2D w x 1 1) ^ 2 +
          2 * (linearStrain2D w x 0 1) ^ 2 := by field_simp
      rwa [heq] at h3
    have hfrob_eq : frobInner2D (linearStrain2D w x) (linearStrain2D w x) =
        (1 / 2 : ℝ) * (div2D w x) ^ 2 +
          ((1 / 2 : ℝ) * (linearStrain2D w x 0 0 - linearStrain2D w x 1 1) ^ 2 +
            2 * (linearStrain2D w x 0 1) ^ 2) := by
      rw [frobInner2D_explicit, hsymm, htr]; ring
    linarith [hdiv_le w]
  rw [frobInner2D_elasticStress2D_linearStrain2D, Real.norm_eq_abs]
  have habs1 : |lam * div2D u x * div2D η x| ≤
      |lam| * ((1 / 2 : ℝ) * ((div2D u x) ^ 2 + (div2D η x) ^ 2)) := by
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by nlinarith [sq_nonneg (div2D u x + div2D η x)],
      by nlinarith [sq_nonneg (div2D u x - div2D η x)]⟩) (abs_nonneg lam)
  have habs2 : |2 * mu * frobInner2D (linearStrain2D u x) (linearStrain2D η x)| ≤
      mu * (frobInner2D (linearStrain2D u x) (linearStrain2D u x) +
        frobInner2D (linearStrain2D η x) (linearStrain2D η x)) := by
    calc |2 * mu * frobInner2D (linearStrain2D u x) (linearStrain2D η x)|
      _ = (2 * mu) * |frobInner2D (linearStrain2D u x) (linearStrain2D η x)| := by
          rw [abs_mul, abs_of_pos (mul_pos zero_lt_two hshear)]
      _ ≤ (2 * mu) * ((1 / 2 : ℝ) * (frobInner2D (linearStrain2D u x) (linearStrain2D u x) +
            frobInner2D (linearStrain2D η x) (linearStrain2D η x))) :=
          mul_le_mul_of_nonneg_left (frobInner2D_abs_le _ _) (by positivity)
      _ = mu * (frobInner2D (linearStrain2D u x) (linearStrain2D u x) +
            frobInner2D (linearStrain2D η x) (linearStrain2D η x)) := by ring
  have h3 : |lam| * ((1 / 2 : ℝ) * ((div2D u x) ^ 2 + (div2D η x) ^ 2)) ≤
      (|lam| * (lam + mu)⁻¹) * (intralayerDensity lam mu u x + intralayerDensity lam mu η x) := by
    nlinarith [hdiv_le u, hdiv_le η, abs_nonneg lam]
  have h4 : mu * (frobInner2D (linearStrain2D u x) (linearStrain2D u x) +
      frobInner2D (linearStrain2D η x) (linearStrain2D η x)) ≤
      (mu * ((lam + mu)⁻¹ + mu⁻¹)) *
        (intralayerDensity lam mu u x + intralayerDensity lam mu η x) := by
    nlinarith [hfrob_le u, hfrob_le η, hshear.le]
  dsimp only [Pi.add_apply]
  have htri := abs_add_le (lam * div2D u x * div2D η x)
    (2 * mu * frobInner2D (linearStrain2D u x) (linearStrain2D η x))
  linear_combination htri + habs1 + habs2 + h3 + h4

/-- Gateaux derivative of `intralayerEnergy` for positive bulk and shear moduli
$\lambda + \mu > 0$, $\mu > 0$. -/
theorem hasDerivAt_intralayerEnergy (A_M : Matrix (Fin 2) (Fin 2) ℝ)
    {lam mu : ℝ} (hbulk : 0 < lam + mu) (hshear : 0 < mu)
    {u η : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu : ∀ x ∈ unitCell A_M, DifferentiableAt ℝ u x)
    (hη : ∀ x ∈ unitCell A_M, DifferentiableAt ℝ η x)
    (hiu : IntegrableOn (intralayerDensity lam mu u) (unitCell A_M))
    (hiη : IntegrableOn (intralayerDensity lam mu η) (unitCell A_M)) :
    HasDerivAt (fun t : ℝ ↦ intralayerEnergy A_M lam mu (u + t • η))
      (∫ x in unitCell A_M, frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x)) 0 := by
  have hic := integrableOn_stress_inner_strain hbulk hshear hiu hiη
  have hpoly : ∀ t : ℝ, intralayerEnergy A_M lam mu (u + t • η) =
      intralayerEnergy A_M lam mu u +
        t * (∫ x in unitCell A_M, frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x)) +
        t ^ 2 * intralayerEnergy A_M lam mu η := by
    intro t
    have h1 := integral_add hiu (hic.const_mul t)
    have h2 := integral_add (hiu.add (hic.const_mul t)) (hiη.const_mul (t ^ 2))
    simp only [Pi.add_apply] at h1 h2
    simp only [intralayerEnergy_def]
    rw [← integral_const_mul, ← integral_const_mul, ← h1, ← h2]
    exact MeasureTheory.setIntegral_congr_fun₀ (nullMeasurableSet_unitCell A_M)
      fun x hx ↦ intralayerDensity_add_smul_eq lam mu (hu x hx) (hη x hx) t
  have hd1 := ((hasDerivAt_id (0 : ℝ)).mul_const
    (∫ x in unitCell A_M, frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x))).const_add
    (intralayerEnergy A_M lam mu u)
  have hd2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const (intralayerEnergy A_M lam mu η)
  convert hd1.add hd2 using 1
  · ext t
    dsimp only [Pi.add_apply]
    exact hpoly t
  · simp

/-! ### 2. Nonlinear Interlayer Forcing and Misfit Gateaux Derivative -/

/-- Nonlinear interlayer forcing $\mathbf{F}_{\mathcal{M}}[\mathbf{v}](\mathbf{x}) =
\frac{1}{2} \nabla \Phi_1(\mathbf{b}_{1 \to 2}^{\mathrm{lin}}(\mathbf{x}) +
  \mathbf{v}(\mathbf{x})) -
\frac{1}{2} \nabla \Phi_2(\mathbf{b}_{2 \to 1}^{\mathrm{lin}}(\mathbf{x}) -
  \mathbf{v}(\mathbf{x}))$. -/
def interlayerForce (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ)
    (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (1 / 2 : ℝ) * fderiv ℝ Φ₁ (disregistryLin12 A₁ A₂ x + v x) (Pi.single i 1) -
    (1 / 2 : ℝ) * fderiv ℝ Φ₂ (disregistryLin21 A₁ A₂ x - v x) (Pi.single i 1)

/-- Definitional unfolding of `interlayerForce`. -/
theorem interlayerForce_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ)
    (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) (i : Fin 2) :
    interlayerForce A₁ A₂ Φ₁ Φ₂ v x i =
      (1 / 2 : ℝ) * fderiv ℝ Φ₁ (disregistryLin12 A₁ A₂ x + v x) (Pi.single i 1) -
        (1 / 2 : ℝ) * fderiv ℝ Φ₂ (disregistryLin21 A₁ A₂ x - v x) (Pi.single i 1) := by
  rfl

private theorem fderiv_single_eq_gradient (Φ : (Fin 2 → ℝ) → ℝ) (p : Fin 2 → ℝ) (i : Fin 2) :
    fderiv ℝ Φ p (Pi.single i 1) =
      gradient (Φ ∘ EuclideanSpace.equiv (Fin 2) ℝ)
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm p) i := by
  let e := EuclideanSpace.equiv (Fin 2) ℝ
  have hsingle : (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ))
      (EuclideanSpace.single i (1 : ℝ)) = Pi.single i 1 := by
    ext j; simp [e, PiLp.single_apply, Pi.single_apply]
  have hinner : ⟪gradient (Φ ∘ e) (e.symm p), EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      gradient (Φ ∘ e) (e.symm p) i := by
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [← hinner, inner_gradient_left]
  by_cases hΦ : DifferentiableAt ℝ Φ p
  · have hcomp : DifferentiableAt ℝ Φ (e (e.symm p)) := by rw [e.apply_symm_apply]; exact hΦ
    rw [fderiv_comp (e.symm p) hcomp e.toContinuousLinearEquiv.differentiableAt,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv,
      e.apply_symm_apply, hsingle]
  · have hnot : ¬ DifferentiableAt ℝ (Φ ∘ e) (e.symm p) := fun hc ↦
      hΦ (by
        have heq : Φ = (Φ ∘ e) ∘ e.symm := funext fun y ↦ by
          rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply]
        rw [heq]
        exact hc.comp p e.symm.toContinuousLinearEquiv.differentiableAt)
    rw [fderiv_zero_of_not_differentiableAt hΦ, fderiv_zero_of_not_differentiableAt hnot]
    simp

/-- Euclidean `gradient` characterization of `interlayerForce`. -/
theorem interlayerForce_eq_gradient (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ) (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) (i : Fin 2) :
    interlayerForce A₁ A₂ Φ₁ Φ₂ v x i =
      (1 / 2 : ℝ) * gradient (Φ₁ ∘ EuclideanSpace.equiv (Fin 2) ℝ)
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm (disregistryLin12 A₁ A₂ x + v x)) i -
        (1 / 2 : ℝ) * gradient (Φ₂ ∘ EuclideanSpace.equiv (Fin 2) ℝ)
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm (disregistryLin21 A₁ A₂ x - v x)) i := by
  rw [interlayerForce_def, fderiv_single_eq_gradient, fderiv_single_eq_gradient]

private theorem fderiv_apply_eq_sum (L : (Fin 2 → ℝ) →L[ℝ] ℝ) (z : Fin 2 → ℝ) :
    L z = ∑ i : Fin 2, L (Pi.single i 1) * z i := by
  have hz : z = ∑ i : Fin 2, z i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Directional Gateaux derivative of the pointwise interlayer misfit energy density at $t = 0$. -/
theorem hasDerivAt_interlayerPointwiseEnergy (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ) (v w : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ)
    (hΦ₁ : DifferentiableAt ℝ Φ₁ (disregistryLin12 A₁ A₂ x + v x))
    (hΦ₂ : DifferentiableAt ℝ Φ₂ (disregistryLin21 A₁ A₂ x - v x)) :
    HasDerivAt
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (Φ₁ (disregistryLin12 A₁ A₂ x + v x + t • w x) +
        Φ₂ (disregistryLin21 A₁ A₂ x - v x - t • w x)))
      (∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ v x i * w x i) 0 := by
  have hg₁ : HasDerivAt (fun t : ℝ ↦ disregistryLin12 A₁ A₂ x + v x + t • w x) (w x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w x)).const_add
      (disregistryLin12 A₁ A₂ x + v x)
  have hg₂ : HasDerivAt (fun t : ℝ ↦ disregistryLin21 A₁ A₂ x - v x - t • w x) (-w x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w x)).const_sub
      (disregistryLin21 A₁ A₂ x - v x)
  have hΦ₁' : DifferentiableAt ℝ Φ₁ (disregistryLin12 A₁ A₂ x + v x + (0 : ℝ) • w x) := by
    simpa using hΦ₁
  have hΦ₂' : DifferentiableAt ℝ Φ₂ (disregistryLin21 A₁ A₂ x - v x - (0 : ℝ) • w x) := by
    simpa using hΦ₂
  have hd := ((hΦ₁'.hasFDerivAt.comp_hasDerivAt 0 hg₁).add
    (hΦ₂'.hasFDerivAt.comp_hasDerivAt 0 hg₂)).const_mul (1 / 2 : ℝ)
  convert hd using 1
  · ext t; rfl
  · simp only [zero_smul, add_zero, sub_zero, map_neg]
    rw [fderiv_apply_eq_sum, fderiv_apply_eq_sum]
    simp only [interlayerForce_def, Fin.sum_univ_two]
    ring

/-- Global uniform norm bound for any continuous lattice-periodic function when $\det A \neq 0$. -/
theorem exists_norm_bound_of_isLatticePeriodic {E : Type*} [NormedAddCommGroup E]
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0)
    {g : (Fin 2 → ℝ) → E} (hcont : Continuous g) (hper : IsLatticePeriodic A g) :
    ∃ B : ℝ, ∀ z : Fin 2 → ℝ, ‖g z‖ ≤ B := by
  have hK :
      IsCompact ((Matrix.toLin' A) '' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (Matrix.toLin' A).continuous_of_finiteDimensional
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B, fun z ↦ ?_⟩
  let r : Fin 2 → ℝ := A.mulVec (fun i ↦ (⌊A⁻¹.mulVec z i⌋ : ℝ))
  have hmem : z - r ∈ (Matrix.toLin' A) '' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    refine ⟨fun i ↦ A⁻¹.mulVec z i - (⌊A⁻¹.mulVec z i⌋ : ℝ),
      fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    change A.mulVec (A⁻¹.mulVec z - fun i ↦ (⌊A⁻¹.mulVec z i⌋ : ℝ)) = z - r
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  have hgeq : g z = g (z - r) := by
    have h := (isLatticePeriodic_iff A g).mp hper (z - r) r (mulVec_intCast_mem_latticeSubgroup A _)
    rwa [sub_add_cancel] at h
  rw [hgeq]
  exact hB (z - r) hmem

private theorem isLatticePeriodic_fderiv {A : Matrix (Fin 2) (Fin 2) ℝ} {Φ : (Fin 2 → ℝ) → ℝ}
    (hC1 : ContDiff ℝ 1 Φ) (hper : IsLatticePeriodic A Φ) :
    IsLatticePeriodic A (fderiv ℝ Φ) := by
  rw [isLatticePeriodic_iff]
  intro x r hr
  have hd : DifferentiableAt ℝ Φ (x + r) := (hC1.differentiable one_ne_zero) (x + r)
  have hcomp := hd.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const r)
  rw [ContinuousLinearMap.comp_id] at hcomp
  have hcomp' : HasFDerivAt Φ (fderiv ℝ Φ (x + r)) x := by
    convert hcomp using 1
    ext y
    exact ((isLatticePeriodic_iff A Φ).mp hper y r hr).symm
  exact hcomp'.fderiv.symm

/-- Gateaux derivative of `interlayerMisfitEnergy` at $t = 0$ for $C^1$ lattice-periodic GSFE
potentials $\Phi_1, \Phi_2$ and integrable test displacements. -/
theorem hasDerivAt_interlayerMisfitEnergy (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {v w : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hv_meas : AEStronglyMeasurable v (volume.restrict (unitCell (moireMatrix A₁ A₂))))
    (hw_int : IntegrableOn w (unitCell (moireMatrix A₁ A₂))) :
    HasDerivAt (fun t : ℝ ↦ interlayerMisfitEnergy A₁ A₂ Φ₁ Φ₂ (v + t • w))
      (∫ x in unitCell (moireMatrix A₁ A₂),
        ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ v x i * w x i) 0 := by
  have hΦ₁ : Differentiable ℝ Φ₁ := hΦ₁_C1.differentiable one_ne_zero
  have hΦ₂ : Differentiable ℝ Φ₂ := hΦ₂_C1.differentiable one_ne_zero
  obtain ⟨B₁, hB₁⟩ := exists_norm_bound_of_isLatticePeriodic h₂ hΦ₁.continuous hΦ₁_per
  obtain ⟨B₂, hB₂⟩ := exists_norm_bound_of_isLatticePeriodic h₁ hΦ₂.continuous hΦ₂_per
  obtain ⟨M₁, hM₁⟩ := exists_norm_bound_of_isLatticePeriodic h₂
    (hΦ₁_C1.continuous_fderiv one_ne_zero) (isLatticePeriodic_fderiv hΦ₁_C1 hΦ₁_per)
  obtain ⟨M₂, hM₂⟩ := exists_norm_bound_of_isLatticePeriodic h₁
    (hΦ₂_C1.continuous_fderiv one_ne_zero) (isLatticePeriodic_fderiv hΦ₂_C1 hΦ₂_per)
  let μ := volume.restrict (unitCell (moireMatrix A₁ A₂))
  let F : ℝ → (Fin 2 → ℝ) → ℝ := fun t x ↦
    (1 / 2 : ℝ) * (Φ₁ (disregistryLin12 A₁ A₂ x + (v + t • w) x) +
      Φ₂ (disregistryLin21 A₁ A₂ x - (v + t • w) x))
  let F' : ℝ → (Fin 2 → ℝ) → ℝ := fun t x ↦
    ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ (v + t • w) x i * w x i
  have hb12 : AEStronglyMeasurable (disregistryLin12 A₁ A₂) μ :=
    (disregistryLin12 A₁ A₂).continuous_of_finiteDimensional.aestronglyMeasurable
  have hb21 : AEStronglyMeasurable (disregistryLin21 A₁ A₂) μ :=
    (disregistryLin21 A₁ A₂).continuous_of_finiteDimensional.aestronglyMeasurable
  have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) μ := fun t ↦
    ((hΦ₁.continuous.comp_aestronglyMeasurable
        (hb12.add (hv_meas.add (hw_int.aestronglyMeasurable.const_smul t)))).add
      (hΦ₂.continuous.comp_aestronglyMeasurable
        (hb21.sub (hv_meas.add (hw_int.aestronglyMeasurable.const_smul t))))).const_mul _
  have hv0 : v + (0 : ℝ) • w = v := by ext x i; simp
  have hint0 : Integrable (F 0) μ := by
    refine (integrableOn_const (C := (1 / 2 : ℝ) * (B₁ + B₂))
      (measure_unitCell_lt_top (moireMatrix A₁ A₂)).ne).mono' (hF_meas 0)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    calc ‖F 0 x‖
      _ = (1 / 2 : ℝ) * ‖Φ₁ (disregistryLin12 A₁ A₂ x + (v + (0 : ℝ) • w) x) +
            Φ₂ (disregistryLin21 A₁ A₂ x - (v + (0 : ℝ) • w) x)‖ := by
          simp [F, norm_mul]
      _ ≤ (1 / 2 : ℝ) * (B₁ + B₂) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hB₁ _) (hB₂ _)))
            (by norm_num)
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    have hterm : ∀ i : Fin 2, AEStronglyMeasurable
        (fun x ↦ interlayerForce A₁ A₂ Φ₁ Φ₂ v x i * w x i) μ := fun i ↦ by
      have h1 := (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.measurable.comp
        (measurable_fderiv ℝ Φ₁)).comp_aemeasurable
          (hb12.add hv_meas).aemeasurable).aestronglyMeasurable
      have h2 := (((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.measurable.comp
        (measurable_fderiv ℝ Φ₂)).comp_aemeasurable
          (hb21.sub hv_meas).aemeasurable).aestronglyMeasurable
      exact ((h1.const_mul (1 / 2 : ℝ)).sub (h2.const_mul (1 / 2 : ℝ))).mul
        ((continuous_apply i).comp_aestronglyMeasurable hw_int.aestronglyMeasurable)
    simp_rw [F', hv0, Fin.sum_univ_two]
    exact (hterm 0).add (hterm 1)
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t x‖ ≤ (M₁ + M₂) * ‖w x‖ := by
    refine Filter.Eventually.of_forall fun x t _ ↦ ?_
    have hsingle : ∀ i : Fin 2, ‖(Pi.single i (1 : ℝ) : Fin 2 → ℝ)‖ = 1 := fun i ↦ by
      simp [Pi.norm_single]
    have hfi : ∀ i : Fin 2,
        |interlayerForce A₁ A₂ Φ₁ Φ₂ (v + t • w) x i| ≤ (1 / 2 : ℝ) * (M₁ + M₂) := fun i ↦ by
      have h1 :
          |fderiv ℝ Φ₁ (disregistryLin12 A₁ A₂ x + (v + t • w) x) (Pi.single i 1)| ≤ M₁ := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (by rw [hsingle i, mul_one]; exact hM₁ _)
      have h2 :
          |fderiv ℝ Φ₂ (disregistryLin21 A₁ A₂ x - (v + t • w) x) (Pi.single i 1)| ≤ M₂ := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (by rw [hsingle i, mul_one]; exact hM₂ _)
      have habs := abs_sub
        ((1 / 2 : ℝ) * fderiv ℝ Φ₁ (disregistryLin12 A₁ A₂ x + (v + t • w) x) (Pi.single i 1))
        ((1 / 2 : ℝ) * fderiv ℝ Φ₂ (disregistryLin21 A₁ A₂ x - (v + t • w) x) (Pi.single i 1))
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [abs_mul, abs_mul, hhalf] at habs
      change |interlayerForce A₁ A₂ Φ₁ Φ₂ (v + t • w) x i| ≤ _
      rw [interlayerForce_def]; linarith
    have hMnn : 0 ≤ (1 / 2 : ℝ) * (M₁ + M₂) :=
      mul_nonneg (by norm_num) (add_nonneg (le_trans (norm_nonneg _) (hM₁ 0))
        (le_trans (norm_nonneg _) (hM₂ 0)))
    simp only [F', Real.norm_eq_abs, Fin.sum_univ_two]
    have h0 : |interlayerForce A₁ A₂ Φ₁ Φ₂ (v + t • w) x 0 * w x 0| ≤
        (1 / 2 : ℝ) * (M₁ + M₂) * ‖w x‖ := by
      rw [abs_mul]; exact mul_le_mul (hfi 0) (norm_le_pi_norm (w x) 0) (abs_nonneg _) hMnn
    have h1 : |interlayerForce A₁ A₂ Φ₁ Φ₂ (v + t • w) x 1 * w x 1| ≤
        (1 / 2 : ℝ) * (M₁ + M₂) * ‖w x‖ := by
      rw [abs_mul]; exact mul_le_mul (hfi 1) (norm_le_pi_norm (w x) 1) (abs_nonneg _) hMnn
    linarith [abs_add_le (interlayerForce A₁ A₂ Φ₁ Φ₂ (v + t • w) x 0 * w x 0)
      (interlayerForce A₁ A₂ Φ₁ Φ₂ (v + t • w) x 1 * w x 1)]
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (F · x) (F' t x) t := by
    refine Filter.Eventually.of_forall fun x t _ ↦ ?_
    have hbase := hasDerivAt_interlayerPointwiseEnergy A₁ A₂ Φ₁ Φ₂ (v + t • w) w x
      (hΦ₁ _) (hΦ₂ _)
    have hsub_t : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hshift : HasDerivAt
        ((fun u_1 : ℝ ↦ (1 / 2 : ℝ) * (Φ₁ (disregistryLin12 A₁ A₂ x + (v + t • w) x + u_1 • w x) +
          Φ₂ (disregistryLin21 A₁ A₂ x - (v + t • w) x - u_1 • w x))) ∘ (fun s : ℝ ↦ s - t))
        ((F' t x) * 1) t :=
      HasDerivAt.comp (h := fun s : ℝ ↦ s - t) t (by rwa [sub_self]) hsub_t
    rw [mul_one] at hshift
    refine hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    have e1 : disregistryLin12 A₁ A₂ x + (v + t • w) x + (s - t) • w x =
        disregistryLin12 A₁ A₂ x + (v + s • w) x := by ext i; simp; ring
    have e2 : disregistryLin21 A₁ A₂ x - (v + t • w) x - (s - t) • w x =
        disregistryLin21 A₁ A₂ x - (v + s • w) x := by ext i; simp; ring
    simp only [F, Function.comp_apply, e1, e2]
  have hres :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
      (Filter.Eventually.of_forall hF_meas) hint0 hF'_meas h_bound
      (hw_int.norm.const_mul (M₁ + M₂)) h_diff).2
  convert hres using 1
  · ext t; rfl
  · simp [F', μ]

/-! ### 3. Weak Euler--Lagrange Variational Identities -/

private lemma hasDerivAt_interlayerMisfitEnergy_of_diff (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u₁ u₂ w : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₁ x)
    (hu₂ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₂ x)
    (hw_int : IntegrableOn w (unitCell (moireMatrix A₁ A₂))) :
    HasDerivAt (fun t : ℝ ↦ interlayerMisfitEnergy A₁ A₂ Φ₁ Φ₂ ((u₁ - u₂) + t • w))
      (∫ x in unitCell (moireMatrix A₁ A₂),
        ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i * w x i) 0 :=
  hasDerivAt_interlayerMisfitEnergy A₁ A₂ h₁ h₂ hΦ₁_C1 hΦ₂_C1 hΦ₁_per hΦ₂_per
    ((aestronglyMeasurable_of_differentiableAt_on hu₁).sub
      (aestronglyMeasurable_of_differentiableAt_on hu₂)) hw_int

/-- Gateaux derivative of `bilayerTotalEnergy` at $t = 0$ for $C^1$ lattice-periodic GSFE
potentials $\Phi_1, \Phi_2$ and positive bulk and shear moduli. -/
theorem hasDerivAt_bilayerTotalEnergy (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) {lam₁ mu₁ lam₂ mu₂ : ℝ}
    (hbulk₁ : 0 < lam₁ + mu₁) (hshear₁ : 0 < mu₁) (hbulk₂ : 0 < lam₂ + mu₂) (hshear₂ : 0 < mu₂)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u₁ u₂ η₁ η₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₁ x)
    (hu₂ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₂ x)
    (hη₁ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ η₁ x)
    (hη₂ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ η₂ x)
    (hiu₁ : IntegrableOn (intralayerDensity lam₁ mu₁ u₁) (unitCell (moireMatrix A₁ A₂)))
    (hiu₂ : IntegrableOn (intralayerDensity lam₂ mu₂ u₂) (unitCell (moireMatrix A₁ A₂)))
    (hiη₁ : IntegrableOn (intralayerDensity lam₁ mu₁ η₁) (unitCell (moireMatrix A₁ A₂)))
    (hiη₂ : IntegrableOn (intralayerDensity lam₂ mu₂ η₂) (unitCell (moireMatrix A₁ A₂)))
    (hη₁_int : IntegrableOn η₁ (unitCell (moireMatrix A₁ A₂)))
    (hη₂_int : IntegrableOn η₂ (unitCell (moireMatrix A₁ A₂))) :
    HasDerivAt
      (fun t : ℝ ↦
        bilayerTotalEnergy A₁ A₂ lam₁ mu₁ lam₂ mu₂ Φ₁ Φ₂ (u₁ + t • η₁) (u₂ + t • η₂))
      ((∫ x in unitCell (moireMatrix A₁ A₂),
          frobInner2D (elasticStress2D lam₁ mu₁ u₁ x) (linearStrain2D η₁ x)) +
        (∫ x in unitCell (moireMatrix A₁ A₂),
          frobInner2D (elasticStress2D lam₂ mu₂ u₂ x) (linearStrain2D η₂ x)) +
        (∫ x in unitCell (moireMatrix A₁ A₂),
          ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i * (η₁ x i - η₂ x i))) 0 := by
  have hd1 := hasDerivAt_intralayerEnergy (moireMatrix A₁ A₂) hbulk₁ hshear₁ hu₁ hη₁ hiu₁ hiη₁
  have hd2 := hasDerivAt_intralayerEnergy (moireMatrix A₁ A₂) hbulk₂ hshear₂ hu₂ hη₂ hiu₂ hiη₂
  have hd3 := hasDerivAt_interlayerMisfitEnergy_of_diff A₁ A₂ h₁ h₂ hΦ₁_C1 hΦ₂_C1
    hΦ₁_per hΦ₂_per hu₁ hu₂ (hη₁_int.sub hη₂_int)
  convert (hd1.add hd2).add hd3 using 1
  ext t
  have hv : u₁ + t • η₁ - (u₂ + t • η₂) = (u₁ - u₂) + t • (η₁ - η₂) := by ext x i; simp; ring
  simp only [bilayerTotalEnergy_def, Pi.add_apply, hv]

/-- Weak Euler--Lagrange variational equation for a local minimizer $(\mathbf{u}_1, \mathbf{u}_2)$
of `bilayerTotalEnergy`. -/
theorem weak_euler_lagrange_bilayerTotalEnergy (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) {lam₁ mu₁ lam₂ mu₂ : ℝ}
    (hbulk₁ : 0 < lam₁ + mu₁) (hshear₁ : 0 < mu₁) (hbulk₂ : 0 < lam₂ + mu₂) (hshear₂ : 0 < mu₂)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u₁ u₂ η₁ η₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₁ x)
    (hu₂ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₂ x)
    (hη₁ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ η₁ x)
    (hη₂ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ η₂ x)
    (hiu₁ : IntegrableOn (intralayerDensity lam₁ mu₁ u₁) (unitCell (moireMatrix A₁ A₂)))
    (hiu₂ : IntegrableOn (intralayerDensity lam₂ mu₂ u₂) (unitCell (moireMatrix A₁ A₂)))
    (hiη₁ : IntegrableOn (intralayerDensity lam₁ mu₁ η₁) (unitCell (moireMatrix A₁ A₂)))
    (hiη₂ : IntegrableOn (intralayerDensity lam₂ mu₂ η₂) (unitCell (moireMatrix A₁ A₂)))
    (hη₁_int : IntegrableOn η₁ (unitCell (moireMatrix A₁ A₂)))
    (hη₂_int : IntegrableOn η₂ (unitCell (moireMatrix A₁ A₂)))
    (hmin : IsLocalMin (fun t : ℝ ↦
      bilayerTotalEnergy A₁ A₂ lam₁ mu₁ lam₂ mu₂ Φ₁ Φ₂ (u₁ + t • η₁) (u₂ + t • η₂)) 0) :
    (∫ x in unitCell (moireMatrix A₁ A₂),
        frobInner2D (elasticStress2D lam₁ mu₁ u₁ x) (linearStrain2D η₁ x)) +
      (∫ x in unitCell (moireMatrix A₁ A₂),
        frobInner2D (elasticStress2D lam₂ mu₂ u₂ x) (linearStrain2D η₂ x)) +
      (∫ x in unitCell (moireMatrix A₁ A₂),
        ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i * (η₁ x i - η₂ x i)) = 0 := by
  have hd := hasDerivAt_bilayerTotalEnergy A₁ A₂ h₁ h₂ hbulk₁ hshear₁ hbulk₂ hshear₂
    hΦ₁_C1 hΦ₂_C1 hΦ₁_per hΦ₂_per hu₁ hu₂ hη₁ hη₂ hiu₁ hiu₂ hiη₁ hiη₂ hη₁_int hη₂_int
  rw [← hd.deriv]
  exact hmin.deriv_eq_zero

/-- Layer 1 decoupled weak Euler--Lagrange variational equation:
$\int_{\Gamma_{\mathcal{M}}} \sigma_1(\mathbf{u}_1) :
  \varepsilon(\boldsymbol{\eta}_1) \, d\mathbf{x} =
-\int_{\Gamma_{\mathcal{M}}} \mathbf{F}_{\mathcal{M}}[\mathbf{u}_1 - \mathbf{u}_2] \cdot
  \boldsymbol{\eta}_1 \, d\mathbf{x}$. -/
theorem weak_euler_lagrange_layer1 (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) {lam₁ mu₁ lam₂ mu₂ : ℝ}
    (hbulk₁ : 0 < lam₁ + mu₁) (hshear₁ : 0 < mu₁)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u₁ u₂ η₁ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₁ x)
    (hu₂ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₂ x)
    (hη₁ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ η₁ x)
    (hiu₁ : IntegrableOn (intralayerDensity lam₁ mu₁ u₁) (unitCell (moireMatrix A₁ A₂)))
    (hiη₁ : IntegrableOn (intralayerDensity lam₁ mu₁ η₁) (unitCell (moireMatrix A₁ A₂)))
    (hη₁_int : IntegrableOn η₁ (unitCell (moireMatrix A₁ A₂)))
    (hmin : IsLocalMin (fun t : ℝ ↦
      bilayerTotalEnergy A₁ A₂ lam₁ mu₁ lam₂ mu₂ Φ₁ Φ₂ (u₁ + t • η₁) u₂) 0) :
    (∫ x in unitCell (moireMatrix A₁ A₂),
        frobInner2D (elasticStress2D lam₁ mu₁ u₁ x) (linearStrain2D η₁ x)) =
      -(∫ x in unitCell (moireMatrix A₁ A₂),
        ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i * η₁ x i) := by
  have hd1 := hasDerivAt_intralayerEnergy (moireMatrix A₁ A₂) hbulk₁ hshear₁ hu₁ hη₁ hiu₁ hiη₁
  have hd3 := hasDerivAt_interlayerMisfitEnergy_of_diff A₁ A₂ h₁ h₂ hΦ₁_C1 hΦ₂_C1
    hΦ₁_per hΦ₂_per hu₁ hu₂ hη₁_int
  have hdt : HasDerivAt
      (fun t : ℝ ↦ bilayerTotalEnergy A₁ A₂ lam₁ mu₁ lam₂ mu₂ Φ₁ Φ₂ (u₁ + t • η₁) u₂)
      ((∫ x in unitCell (moireMatrix A₁ A₂),
          frobInner2D (elasticStress2D lam₁ mu₁ u₁ x) (linearStrain2D η₁ x)) +
        (∫ x in unitCell (moireMatrix A₁ A₂),
          ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i * η₁ x i)) 0 := by
    have hd12 := hd1.add_const (intralayerEnergy (moireMatrix A₁ A₂) lam₂ mu₂ u₂)
    convert hd12.add hd3 using 1
    ext t
    have hv : u₁ + t • η₁ - u₂ = (u₁ - u₂) + t • η₁ := by ext x i; simp; ring
    simp only [bilayerTotalEnergy_def, Pi.add_apply, hv]
  have h0 : (∫ x in unitCell (moireMatrix A₁ A₂),
      frobInner2D (elasticStress2D lam₁ mu₁ u₁ x) (linearStrain2D η₁ x)) +
      (∫ x in unitCell (moireMatrix A₁ A₂),
        ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i * η₁ x i) = 0 := by
    rw [← hdt.deriv]
    exact hmin.deriv_eq_zero
  exact eq_neg_of_add_eq_zero_left h0

/-- Layer 2 decoupled weak Euler--Lagrange variational equation:
$\int_{\Gamma_{\mathcal{M}}} \sigma_2(\mathbf{u}_2) :
  \varepsilon(\boldsymbol{\eta}_2) \, d\mathbf{x} =
\int_{\Gamma_{\mathcal{M}}} \mathbf{F}_{\mathcal{M}}[\mathbf{u}_1 - \mathbf{u}_2] \cdot
  \boldsymbol{\eta}_2 \, d\mathbf{x}$. -/
theorem weak_euler_lagrange_layer2 (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) {lam₁ mu₁ lam₂ mu₂ : ℝ}
    (hbulk₂ : 0 < lam₂ + mu₂) (hshear₂ : 0 < mu₂)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u₁ u₂ η₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₁ x)
    (hu₂ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₂ x)
    (hη₂ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ η₂ x)
    (hiu₂ : IntegrableOn (intralayerDensity lam₂ mu₂ u₂) (unitCell (moireMatrix A₁ A₂)))
    (hiη₂ : IntegrableOn (intralayerDensity lam₂ mu₂ η₂) (unitCell (moireMatrix A₁ A₂)))
    (hη₂_int : IntegrableOn η₂ (unitCell (moireMatrix A₁ A₂)))
    (hmin : IsLocalMin (fun t : ℝ ↦
      bilayerTotalEnergy A₁ A₂ lam₁ mu₁ lam₂ mu₂ Φ₁ Φ₂ u₁ (u₂ + t • η₂)) 0) :
    (∫ x in unitCell (moireMatrix A₁ A₂),
        frobInner2D (elasticStress2D lam₂ mu₂ u₂ x) (linearStrain2D η₂ x)) =
      (∫ x in unitCell (moireMatrix A₁ A₂),
        ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i * η₂ x i) := by
  have hd2 := hasDerivAt_intralayerEnergy (moireMatrix A₁ A₂) hbulk₂ hshear₂ hu₂ hη₂ hiu₂ hiη₂
  have hd3 := hasDerivAt_interlayerMisfitEnergy_of_diff A₁ A₂ h₁ h₂ hΦ₁_C1 hΦ₂_C1
    hΦ₁_per hΦ₂_per hu₁ hu₂ hη₂_int.neg
  have hdt : HasDerivAt
      (fun t : ℝ ↦ bilayerTotalEnergy A₁ A₂ lam₁ mu₁ lam₂ mu₂ Φ₁ Φ₂ u₁ (u₂ + t • η₂))
      ((∫ x in unitCell (moireMatrix A₁ A₂),
          frobInner2D (elasticStress2D lam₂ mu₂ u₂ x) (linearStrain2D η₂ x)) +
        (∫ x in unitCell (moireMatrix A₁ A₂),
          ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i * (-η₂) x i)) 0 := by
    have hd12 := hd2.const_add (intralayerEnergy (moireMatrix A₁ A₂) lam₁ mu₁ u₁)
    convert hd12.add hd3 using 1
    ext t
    have hv : u₁ - (u₂ + t • η₂) = (u₁ - u₂) + t • (-η₂) := by ext x i; simp; ring
    simp only [bilayerTotalEnergy_def, Pi.add_apply, hv]
  have h0 : (∫ x in unitCell (moireMatrix A₁ A₂),
      frobInner2D (elasticStress2D lam₂ mu₂ u₂ x) (linearStrain2D η₂ x)) +
      (∫ x in unitCell (moireMatrix A₁ A₂),
        ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) x i * (-η₂) x i) = 0 := by
    rw [← hdt.deriv]
    exact hmin.deriv_eq_zero
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, integral_neg] at h0
  linarith

/-- Gateaux derivative of the symmetry-reduced functional `symmBilayerEnergy` at $t = 0$. -/
theorem hasDerivAt_symmBilayerEnergy (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    {lam mu : ℝ} (hbulk : 0 < lam + mu) (hshear : 0 < mu)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0)
    (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u η : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u x)
    (hη : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ η x)
    (hiu : IntegrableOn (intralayerDensity lam mu u) (unitCell (moireMatrix A₁ A₂)))
    (hiη : IntegrableOn (intralayerDensity lam mu η) (unitCell (moireMatrix A₁ A₂)))
    (hη_int : IntegrableOn η (unitCell (moireMatrix A₁ A₂))) :
    HasDerivAt (fun t : ℝ ↦ symmBilayerEnergy A₁ A₂ lam mu Φ₁ Φ₂ (u + t • η))
      (2 * ((∫ x in unitCell (moireMatrix A₁ A₂),
          frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x)) +
        (∫ x in unitCell (moireMatrix A₁ A₂),
          ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ ((2 : ℝ) • u) x i * η x i))) 0 := by
  have hd1 :=
    (hasDerivAt_intralayerEnergy (moireMatrix A₁ A₂) hbulk hshear hu hη hiu hiη).const_mul 2
  have hv_meas : AEStronglyMeasurable ((2 : ℝ) • u)
      (volume.restrict (unitCell (moireMatrix A₁ A₂))) :=
    (aestronglyMeasurable_of_differentiableAt_on hu).const_smul 2
  have hd2 := hasDerivAt_interlayerMisfitEnergy A₁ A₂ h₁ h₂ hΦ₁_C1 hΦ₂_C1
    hΦ₁_per hΦ₂_per hv_meas (Integrable.smul (2 : ℝ) hη_int)
  have h2 : (∫ x in unitCell (moireMatrix A₁ A₂),
      ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ ((2 : ℝ) • u) x i * ((2 : ℝ) • η) x i) =
      2 * (∫ x in unitCell (moireMatrix A₁ A₂),
        ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ ((2 : ℝ) • u) x i * η x i) := by
    rw [← integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun₀ (nullMeasurableSet_unitCell (moireMatrix A₁ A₂))
      fun x _ ↦ ?_
    simp [Fin.sum_univ_two]; ring
  convert hd1.add hd2 using 1
  · ext t
    have hsmul : (2 : ℝ) • (u + t • η) = (2 : ℝ) • u + t • ((2 : ℝ) • η) := by
      ext x i; simp; ring
    simp only [symmBilayerEnergy_def, Pi.add_apply, hsmul]
  · rw [h2]; ring

/-- Weak Euler--Lagrange variational equation for a local minimizer $\mathbf{u}$ of
`symmBilayerEnergy`:
$\int_{\Gamma_{\mathcal{M}}} \sigma(\mathbf{u}) : \varepsilon(\boldsymbol{\eta}) \, d\mathbf{x} +
\int_{\Gamma_{\mathcal{M}}} \mathbf{F}_{\mathcal{M}}[2\mathbf{u}] \cdot \boldsymbol{\eta} \,
d\mathbf{x} = 0$. -/
theorem weak_euler_lagrange_symmBilayerEnergy (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    {lam mu : ℝ} (hbulk : 0 < lam + mu) (hshear : 0 < mu)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0)
    (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u η : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u x)
    (hη : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ η x)
    (hiu : IntegrableOn (intralayerDensity lam mu u) (unitCell (moireMatrix A₁ A₂)))
    (hiη : IntegrableOn (intralayerDensity lam mu η) (unitCell (moireMatrix A₁ A₂)))
    (hη_int : IntegrableOn η (unitCell (moireMatrix A₁ A₂)))
    (hmin : IsLocalMin (fun t : ℝ ↦ symmBilayerEnergy A₁ A₂ lam mu Φ₁ Φ₂ (u + t • η)) 0) :
    (∫ x in unitCell (moireMatrix A₁ A₂),
        frobInner2D (elasticStress2D lam mu u x) (linearStrain2D η x)) +
      (∫ x in unitCell (moireMatrix A₁ A₂),
        ∑ i : Fin 2, interlayerForce A₁ A₂ Φ₁ Φ₂ ((2 : ℝ) • u) x i * η x i) = 0 := by
  have hd := hasDerivAt_symmBilayerEnergy A₁ A₂ hbulk hshear h₁ h₂ hΦ₁_C1 hΦ₂_C1
    hΦ₁_per hΦ₂_per hu hη hiu hiη hη_int
  have hzero := hmin.deriv_eq_zero
  rw [hd.deriv] at hzero
  linarith

/-! ### 4. Linear-Elasticity Uniqueness `u₁ = -u₂` (Section 2.5) -/

private theorem hasDerivAt_line0 (x₁ s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (![t, x₁] : Fin 2 → ℝ)) (Pi.single 0 (1 : ℝ)) s := by
  have h := ((hasDerivAt_id s).smul_const (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)).add_const
    (Pi.single 1 x₁ : Fin 2 → ℝ)
  simpa only [one_smul] using h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    ext k; fin_cases k <;> simp)

private theorem hasDerivAt_line1 (x₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (![x₀, s] : Fin 2 → ℝ)) (Pi.single 1 (1 : ℝ)) t := by
  have h := ((hasDerivAt_id t).smul_const (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ)).add_const
    (Pi.single 0 x₀ : Fin 2 → ℝ)
  simpa only [one_smul] using h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    ext k; fin_cases k <;> simp)

private theorem eq_const_of_isPeriodic_linearStrain2D_zero {A_M : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A_M.det ≠ 0) {w : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hw_diff : Differentiable ℝ w)
    (hw_per : IsLatticePeriodic A_M w) (hstrain : ∀ x, linearStrain2D w x = 0) :
    ∀ x : Fin 2 → ℝ, w x = w 0 := by
  have hjac00 : ∀ x, jacobianMatrix2D w x 0 0 = 0 := fun x ↦ by
    have h := congrFun (congrFun (hstrain x) 0) 0
    simp only [linearStrain2D_def, symmStrainMat_apply, Matrix.zero_apply] at h
    linarith
  have hjac11 : ∀ x, jacobianMatrix2D w x 1 1 = 0 := fun x ↦ by
    have h := congrFun (congrFun (hstrain x) 1) 1
    simp only [linearStrain2D_def, symmStrainMat_apply, Matrix.zero_apply] at h
    linarith
  have hjac01 : ∀ x, jacobianMatrix2D w x 0 1 + jacobianMatrix2D w x 1 0 = 0 := fun x ↦ by
    have h := congrFun (congrFun (hstrain x) 0) 1
    simp only [linearStrain2D_def, symmStrainMat_apply, Matrix.zero_apply] at h
    linarith
  have hw0_const_x0 : ∀ x₀ x₁ : ℝ, w ![x₀, x₁] 0 = w ![0, x₁] 0 := fun x₀ x₁ ↦ by
    let g : ℝ → ℝ := fun s ↦ w ![s, x₁] 0
    have hderiv : ∀ s, HasDerivAt g 0 s := fun s ↦ by
      have hcomp := (differentiableAt_pi.mp (hw_diff ![s, x₁]) 0).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_line0 x₁ s)
      have hval : fderiv ℝ (fun y ↦ w y 0) ![s, x₁] (Pi.single 0 1) = 0 := by
        simpa [jacobianMatrix2D_apply] using hjac00 ![s, x₁]
      rwa [hval] at hcomp
    exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
      (fun s ↦ (hderiv s).deriv) x₀ 0
  have hw1_const_x1 : ∀ x₀ x₁ : ℝ, w ![x₀, x₁] 1 = w ![x₀, 0] 1 := fun x₀ x₁ ↦ by
    let g : ℝ → ℝ := fun t ↦ w ![x₀, t] 1
    have hderiv : ∀ t, HasDerivAt g 0 t := fun t ↦ by
      have hcomp := (differentiableAt_pi.mp (hw_diff ![x₀, t]) 1).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_line1 x₀ t)
      have hval : fderiv ℝ (fun y ↦ w y 1) ![x₀, t] (Pi.single 1 1) = 0 := by
        simpa [jacobianMatrix2D_apply] using hjac11 ![x₀, t]
      rwa [hval] at hcomp
    exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
      (fun t ↦ (hderiv t).deriv) x₁ 0
  let c : ℝ := jacobianMatrix2D w ![0, 0] 0 1
  have hjac01_const : ∀ x₀ x₁ : ℝ, jacobianMatrix2D w ![x₀, x₁] 0 1 = c := fun x₀ x₁ ↦ by
    have heq1 : jacobianMatrix2D w ![x₀, x₁] 0 1 = jacobianMatrix2D w ![0, x₁] 0 1 := by
      have hderiv_eq : (fun t ↦ w ![x₀, t] 0) = (fun t ↦ w ![0, t] 0) :=
        funext fun t ↦ hw0_const_x0 x₀ t
      have d1 := ((differentiableAt_pi.mp (hw_diff ![x₀, x₁]) 0).hasFDerivAt.comp_hasDerivAt x₁
        (hasDerivAt_line1 x₀ x₁)).deriv
      have d2 := ((differentiableAt_pi.mp (hw_diff ![0, x₁]) 0).hasFDerivAt.comp_hasDerivAt x₁
        (hasDerivAt_line1 0 x₁)).deriv
      change deriv (fun t ↦ w ![x₀, t] 0) x₁ = fderiv ℝ (fun y ↦ w y 0) ![x₀, x₁] (Pi.single 1 1)
        at d1
      change deriv (fun t ↦ w ![0, t] 0) x₁ = fderiv ℝ (fun y ↦ w y 0) ![0, x₁] (Pi.single 1 1)
        at d2
      rw [← jacobianMatrix2D_apply] at d1 d2
      rw [← d1, ← d2, hderiv_eq]
    have heq2 : jacobianMatrix2D w ![0, x₁] 0 1 = -jacobianMatrix2D w ![0, x₁] 1 0 := by
      linarith [hjac01 ![0, x₁]]
    have heq3 : jacobianMatrix2D w ![0, x₁] 1 0 = jacobianMatrix2D w ![0, 0] 1 0 := by
      have hderiv_eq : (fun s ↦ w ![s, x₁] 1) = (fun s ↦ w ![s, 0] 1) :=
        funext fun s ↦ hw1_const_x1 s x₁
      have d1 := ((differentiableAt_pi.mp (hw_diff ![0, x₁]) 1).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_line0 x₁ 0)).deriv
      have d2 := ((differentiableAt_pi.mp (hw_diff ![0, 0]) 1).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_line0 0 0)).deriv
      change deriv (fun s ↦ w ![s, x₁] 1) 0 = fderiv ℝ (fun y ↦ w y 1) ![0, x₁] (Pi.single 0 1)
        at d1
      change deriv (fun s ↦ w ![s, 0] 1) 0 = fderiv ℝ (fun y ↦ w y 1) ![0, 0] (Pi.single 0 1)
        at d2
      rw [← jacobianMatrix2D_apply] at d1 d2
      rw [← d1, ← d2, hderiv_eq]
    have heq4 : -jacobianMatrix2D w ![0, 0] 1 0 = c := by linarith [hjac01 ![0, 0]]
    linarith
  have hw0_affine : ∀ x : Fin 2 → ℝ, w x 0 = w 0 0 + c * x 1 := fun x ↦ by
    have hx_eq : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have h0_eq : (0 : Fin 2 → ℝ) = ![0, 0] := by ext i; fin_cases i <;> rfl
    have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ w ![0, s] 0 - c * s) 0 t := fun t ↦ by
      have hcomp := (differentiableAt_pi.mp (hw_diff ![0, t]) 0).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_line1 0 t)
      have hval : fderiv ℝ (fun y ↦ w y 0) ![0, t] (Pi.single 1 1) = c := by
        simpa [jacobianMatrix2D_apply] using hjac01_const 0 t
      rw [hval] at hcomp
      have hlin := (hasDerivAt_id t).const_mul c
      have hsub : HasDerivAt (fun s ↦ w ![0, s] 0 - c * s) (c - c * 1) t :=
        (hcomp.sub hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      simpa only [mul_one, sub_self] using hsub
    have hcst := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) (x 1) 0
    simp only [mul_zero, sub_zero] at hcst
    rw [hx_eq, hw0_const_x0 (x 0) (x 1), ← hx_eq, h0_eq]
    linarith
  have hw1_affine : ∀ x : Fin 2 → ℝ, w x 1 = w 0 1 - c * x 0 := fun x ↦ by
    have hx_eq : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have h0_eq : (0 : Fin 2 → ℝ) = ![0, 0] := by ext i; fin_cases i <;> rfl
    have hd : ∀ s : ℝ, HasDerivAt (fun t ↦ w ![t, 0] 1 + c * t) 0 s := fun s ↦ by
      have hcomp := (differentiableAt_pi.mp (hw_diff ![s, 0]) 1).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_line0 0 s)
      have hval : fderiv ℝ (fun y ↦ w y 1) ![s, 0] (Pi.single 0 1) = -c := by
        have h01 := hjac01 ![s, 0]
        have hc := hjac01_const s 0
        rw [← jacobianMatrix2D_apply]
        linarith
      rw [hval] at hcomp
      have hlin := (hasDerivAt_id s).const_mul c
      have hadd : HasDerivAt (fun t ↦ w ![t, 0] 1 + c * t) (-c + c * 1) s :=
        (hcomp.add hlin).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      simpa only [mul_one, neg_add_cancel] using hadd
    have hcst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) (x 0) 0
    simp only [mul_zero, add_zero] at hcst
    rw [hx_eq, hw1_const_x1 (x 0) (x 1), ← hx_eq, h0_eq]
    linarith
  have hc0 : c = 0 := by
    have hr : ∀ n : Fin 2 → ℤ,
        w (A_M.mulVec (fun i ↦ (n i : ℝ))) = w 0 := fun n ↦ by
      have h := (isLatticePeriodic_iff_int A_M w).mp hw_per 0 n
      rwa [zero_add] at h
    have hcol0 : c * A_M 1 0 = 0 := by
      have hv := congrFun (hr ![1, 0]) 0
      rw [hw0_affine] at hv
      have hm1 : A_M.mulVec (fun i ↦ ((![(1 : ℤ), 0] i : ℤ) : ℝ)) 1 = A_M 1 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hm1] at hv
      linarith
    have hcol1 : c * A_M 1 1 = 0 := by
      have hv := congrFun (hr ![0, 1]) 0
      rw [hw0_affine] at hv
      have hm1 : A_M.mulVec (fun i ↦ ((![0, (1 : ℤ)] i : ℤ) : ℝ)) 1 = A_M 1 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hm1] at hv
      linarith
    have hrow0 : c * A_M 0 0 = 0 := by
      have hv := congrFun (hr ![1, 0]) 1
      rw [hw1_affine] at hv
      have hm0 : A_M.mulVec (fun i ↦ ((![(1 : ℤ), 0] i : ℤ) : ℝ)) 0 = A_M 0 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hm0] at hv
      linarith
    have hrow1 : c * A_M 0 1 = 0 := by
      have hv := congrFun (hr ![0, 1]) 1
      rw [hw1_affine] at hv
      have hm0 : A_M.mulVec (fun i ↦ ((![0, (1 : ℤ)] i : ℤ) : ℝ)) 0 = A_M 0 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hm0] at hv
      linarith
    have hdet : c * A_M.det = 0 := by
      rw [Matrix.det_fin_two]
      linear_combination A_M 1 1 * hrow0 - A_M 1 0 * hrow1
    exact (mul_eq_zero.mp hdet).resolve_right hA
  intro x
  ext i
  fin_cases i
  · simp [hw0_affine x, hc0]
  · simp [hw1_affine x, hc0]

private theorem continuous_intralayerDensity_of_contDiff (lam mu : ℝ)
    {w : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hw : ContDiff ℝ 1 w) :
    Continuous (intralayerDensity lam mu w) := by
  have hjac : ∀ i j : Fin 2, Continuous fun x ↦ jacobianMatrix2D w x i j := fun i j ↦ by
    have heq : (fun x ↦ jacobianMatrix2D w x i j) = fun x ↦ fderiv ℝ w x (Pi.single j 1) i := by
      ext x
      have hproj : HasFDerivAt (fun y ↦ w y i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp (fderiv ℝ w x))
          x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp x
          ((hw.differentiable one_ne_zero) x).hasFDerivAt
      rw [jacobianMatrix2D_apply, hproj.fderiv]; rfl
    rw [heq]
    exact (continuous_apply i).comp
      ((ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single j 1)).continuous.comp
        (hw.continuous_fderiv one_ne_zero))
  have hdiv : Continuous (div2D w) := by
    have h : div2D w = fun x ↦ jacobianMatrix2D w x 0 0 + jacobianMatrix2D w x 1 1 := by
      ext x; simp [div2D_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [h]; exact (hjac 0 0).add (hjac 1 1)
  have hls : ∀ i j : Fin 2, Continuous fun x ↦ linearStrain2D w x i j := fun i j ↦ by
    simp_rw [linearStrain2D_def, symmStrainMat_apply]
    exact ((hjac i j).add (hjac j i)).const_mul _
  have heq : intralayerDensity lam mu w = fun x ↦
      (lam / 2) * (div2D w x) ^ 2 +
        mu * (((linearStrain2D w x 0 0 * linearStrain2D w x 0 0 +
          linearStrain2D w x 0 1 * linearStrain2D w x 0 1) +
          linearStrain2D w x 1 0 * linearStrain2D w x 1 0) +
          linearStrain2D w x 1 1 * linearStrain2D w x 1 1) := by
    ext x; rw [intralayerDensity_def, frobInner2D_explicit]
  rw [heq]
  exact ((hdiv.pow 2).const_mul (lam / 2)).add
    (((((hls 0 0).mul (hls 0 0)).add ((hls 0 1).mul (hls 0 1))).add
      ((hls 1 0).mul (hls 1 0))).add ((hls 1 1).mul (hls 1 1)) |>.const_mul mu)

private theorem integrableOn_unitCell_of_contDiff (A_M : Matrix (Fin 2) (Fin 2) ℝ)
    (lam mu : ℝ) {w : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hw : ContDiff ℝ 1 w) :
    IntegrableOn w (unitCell A_M) ∧ IntegrableOn (intralayerDensity lam mu w) (unitCell A_M) := by
  have hint : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : (Fin 2 → ℝ) → E), Continuous f → IntegrableOn f (unitCell A_M) := fun f hf ↦
    (hf.continuousOn.integrableOn_compact
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image
        (Matrix.toLin' A_M).continuous_of_finiteDimensional)).mono_set fun _ hx ↦ by
      obtain ⟨s, hs, rfl⟩ := (mem_unitCell A_M _).mp hx
      exact ⟨s, fun i _ ↦ ⟨(hs i).1, (hs i).2.le⟩, rfl⟩
  exact ⟨hint w hw.continuous, hint _ (continuous_intralayerDensity_of_contDiff lam mu hw)⟩

/-- **Interlayer symmetry uniqueness (real-space $C^1$ formulation)**:
if two $C^1$ lattice-periodic displacements $\mathbf{u}_1, \mathbf{u}_2$ with identical Lamé
moduli $(\lambda, \mu)$ ($\lambda + \mu > 0$, $\mu > 0$) satisfy opposite weak Euler--Lagrange
forcing equations and have mean-zero sum $\int_{\Gamma_{\mathcal{M}}} (\mathbf{u}_1 +
\mathbf{u}_2) = 0$, then $\mathbf{u}_1 = -\mathbf{u}_2$ identically on $\mathbb{R}^2$. -/
theorem eq_neg_of_weak_euler_lagrange_sum_periodic (A_M : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A_M.det ≠ 0) {lam mu : ℝ} (hbulk : 0 < lam + mu) (hshear : 0 < mu)
    {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁_C1 : ContDiff ℝ 1 u₁) (hu₂_C1 : ContDiff ℝ 1 u₂)
    (hu₁_per : IsLatticePeriodic A_M u₁) (hu₂_per : IsLatticePeriodic A_M u₂)
    (hmean : ∫ x in unitCell A_M, (u₁ x + u₂ x) = 0)
    (hwel_sum : ∫ x in unitCell A_M,
      (frobInner2D (elasticStress2D lam mu u₁ x) (linearStrain2D (u₁ + u₂) x) +
        frobInner2D (elasticStress2D lam mu u₂ x) (linearStrain2D (u₁ + u₂) x)) = 0) :
    u₁ = -u₂ := by
  let w : (Fin 2 → ℝ) → (Fin 2 → ℝ) := u₁ + u₂
  have hw_C1 : ContDiff ℝ 1 w := hu₁_C1.add hu₂_C1
  have hw_diff : Differentiable ℝ w := hw_C1.differentiable one_ne_zero
  have hu₁_diff : Differentiable ℝ u₁ := hu₁_C1.differentiable one_ne_zero
  have hu₂_diff : Differentiable ℝ u₂ := hu₂_C1.differentiable one_ne_zero
  have hw_per : IsLatticePeriodic A_M w := by
    rw [isLatticePeriodic_iff]
    intro x r hr
    simp only [w, Pi.add_apply]
    rw [(isLatticePeriodic_iff A_M u₁).mp hu₁_per x r hr,
      (isLatticePeriodic_iff A_M u₂).mp hu₂_per x r hr]
  have hintegrand_eq : ∀ x,
      frobInner2D (elasticStress2D lam mu u₁ x) (linearStrain2D w x) +
        frobInner2D (elasticStress2D lam mu u₂ x) (linearStrain2D w x) =
      2 * intralayerDensity lam mu w x := fun x ↦ by
    have hdiv : div2D w x = div2D u₁ x + div2D u₂ x := div2D_add (hu₁_diff x) (hu₂_diff x)
    have hls : linearStrain2D w x = linearStrain2D u₁ x + linearStrain2D u₂ x :=
      linearStrain2D_add (hu₁_diff x) (hu₂_diff x)
    rw [frobInner2D_elasticStress2D_linearStrain2D, frobInner2D_elasticStress2D_linearStrain2D,
      intralayerDensity_def, hdiv, hls, frobInner2D_add_left]
    ring
  have hE0 : ∫ x in unitCell A_M, intralayerDensity lam mu w x = 0 := by
    have h2 : (∫ x in unitCell A_M, 2 * intralayerDensity lam mu w x) = 0 := by
      change (∫ x in unitCell A_M,
        (frobInner2D (elasticStress2D lam mu u₁ x) (linearStrain2D w x) +
          frobInner2D (elasticStress2D lam mu u₂ x) (linearStrain2D w x))) = 0 at hwel_sum
      simp_rw [hintegrand_eq] at hwel_sum
      exact hwel_sum
    rw [integral_const_mul] at h2
    linarith
  have hcont_dens : Continuous (intralayerDensity lam mu w) :=
    continuous_intralayerDensity_of_contDiff lam mu hw_C1
  have hdens_zero_on : ∀ x ∈ unitCell A_M, intralayerDensity lam mu w x = 0 := by
    have hint_dens : IntegrableOn (intralayerDensity lam mu w) (unitCell A_M) :=
      (integrableOn_unitCell_of_contDiff A_M lam mu hw_C1).2
    have hzero_ae : ∀ᵐ x ∂volume.restrict (unitCell A_M), intralayerDensity lam mu w x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦
          intralayerDensity_nonneg hbulk.le hshear.le w x)
        hint_dens).mp hE0
    have hopen : IsOpen ((Matrix.toLin' A_M) '' {s : Fin 2 → ℝ | ∀ i, 0 < s i ∧ s i < 1}) := by
      have hlin : LinearMap.det (Matrix.toLin' A_M) ≠ 0 := by rwa [LinearMap.det_toLin']
      let e := (LinearMap.equivOfDetNeZero (Matrix.toLin' A_M) hlin).toContinuousLinearEquiv
      have ho : IsOpen {s : Fin 2 → ℝ | ∀ i, 0 < s i ∧ s i < 1} := by
        rw [show {s : Fin 2 → ℝ | ∀ i, 0 < s i ∧ s i < 1} =
            Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1 from by ext s; simp]
        exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
      exact e.toHomeomorph.isOpenMap _ ho
    have hsub : (Matrix.toLin' A_M) '' {s : Fin 2 → ℝ | ∀ i, 0 < s i ∧ s i < 1} ⊆
        unitCell A_M := by
      rintro x ⟨s, hs, rfl⟩
      exact ⟨s, fun i ↦ ⟨(hs i).1.le, (hs i).2⟩, rfl⟩
    have hdense : unitCell A_M ⊆
        closure ((Matrix.toLin' A_M) '' {s : Fin 2 → ℝ | ∀ i, 0 < s i ∧ s i < 1}) := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := (mem_unitCell A_M x).mp hx
      have hs_mem : s ∈ closure {t : Fin 2 → ℝ | ∀ i, 0 < t i ∧ t i < 1} := by
        rw [show {t : Fin 2 → ℝ | ∀ i, 0 < t i ∧ t i < 1} =
            Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1 from by ext t; simp,
          closure_pi_set,
          show closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 from closure_Ioo zero_ne_one]
        exact fun i _ ↦ ⟨(hs i).1, (hs i).2.le⟩
      exact image_closure_subset_closure_image
        (Matrix.toLin' A_M).continuous_of_finiteDimensional ⟨s, hs_mem, rfl⟩
    have hzero_open :
        ∀ x ∈ (Matrix.toLin' A_M) '' {s : Fin 2 → ℝ | ∀ i, 0 < s i ∧ s i < 1},
          intralayerDensity lam mu w x = 0 := by
      intro x hx
      by_contra hne
      have hpos : 0 < intralayerDensity lam mu w x :=
        lt_of_le_of_ne (intralayerDensity_nonneg hbulk.le hshear.le w x) (Ne.symm hne)
      obtain ⟨r, hr_pos, hr_ball⟩ :=
        Metric.continuousAt_iff.mp hcont_dens.continuousAt (intralayerDensity lam mu w x / 2)
          (half_pos hpos)
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hopen x hx
      let ρ := min r δ
      have hρ_pos : 0 < ρ := lt_min hr_pos hδ_pos
      have hsub_ball : Metric.ball x ρ ⊆ unitCell A_M :=
        (Metric.ball_subset_ball (min_le_right _ _)).trans (hδ_ball.trans hsub)
      have hpos_ball : volume (Metric.ball x ρ) ≠ 0 := (Metric.measure_ball_pos volume x hρ_pos).ne'
      have hae_ball : ∀ᵐ y ∂volume.restrict (Metric.ball x ρ),
          intralayerDensity lam mu w y = 0 :=
        ae_mono (Measure.restrict_mono hsub_ball le_rfl) hzero_ae
      have hexists : ∃ y ∈ Metric.ball x ρ, intralayerDensity lam mu w y = 0 := by
        have hev := hae_ball.and (ae_restrict_mem measurableSet_ball)
        by_contra hc
        push Not at hc
        exact hpos_ball <| by
          have : volume.restrict (Metric.ball x ρ) = 0 := by
            rw [Measure.restrict_eq_zero, ← Measure.restrict_apply_self]
            exact MeasureTheory.measure_mono_null
              (μ := volume.restrict (Metric.ball x ρ))
              (s := Metric.ball x ρ)
              (t := {a | ¬(intralayerDensity lam mu w a = 0 ∧ a ∈ Metric.ball x ρ)})
              (fun y hy h ↦ hc y hy h.1)
              (ae_iff.mp hev)
          simpa using congrArg (fun m ↦ m Set.univ) this
      obtain ⟨y, hy_ball, hy0⟩ := hexists
      have hdist := hr_ball ((Metric.ball_subset_ball (min_le_left _ _)) hy_ball)
      rw [hy0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at hdist
      linarith
    intro x hx
    have : (nhdsWithin x
        ((Matrix.toLin' A_M) '' {s : Fin 2 → ℝ | ∀ i, 0 < s i ∧ s i < 1})).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hdense hx)
    exact tendsto_nhds_unique
      (hcont_dens.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ (hzero_open y hy).symm))
  have hdens_zero : ∀ x : Fin 2 → ℝ, intralayerDensity lam mu w x = 0 := by
    intro x
    let n : Fin 2 → ℤ := fun i ↦ ⌊A_M⁻¹.mulVec x i⌋
    let r : Fin 2 → ℝ := A_M.mulVec (fun i ↦ (n i : ℝ))
    have hx_cell : x - r ∈ unitCell A_M := by
      refine ⟨fun i ↦ A_M⁻¹.mulVec x i - (n i : ℝ),
        fun i ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
      change x - r = A_M.mulVec (A_M⁻¹.mulVec x - fun i ↦ (n i : ℝ))
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv A_M (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
    have hw_shift : ∀ y : Fin 2 → ℝ, w (y + r) = w y := fun y ↦
      (isLatticePeriodic_iff_int A_M w).mp hw_per y n
    have hjac_shift : jacobianMatrix2D w x = jacobianMatrix2D w (x - r) := by
      ext i j
      rw [jacobianMatrix2D_apply, jacobianMatrix2D_apply]
      have hd : HasFDerivAt (fun y ↦ w y i)
          ((fderiv ℝ (fun y ↦ w y i) (x - r)).comp (ContinuousLinearMap.id ℝ (Fin 2 → ℝ))) x := by
        have hcomp := (differentiableAt_pi.mp (hw_diff (x - r)) i).hasFDerivAt.comp x
          ((hasFDerivAt_id x).sub_const r)
        refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
        have hper_y := congrFun (hw_shift (y - r)) i
        simpa [sub_add_cancel] using hper_y
      rw [ContinuousLinearMap.comp_id] at hd
      rw [hd.fderiv]
    have hdiv_shift : div2D w x = div2D w (x - r) := by
      rw [div2D_def, div2D_def, hjac_shift]
    have hls_shift : linearStrain2D w x = linearStrain2D w (x - r) := by
      rw [linearStrain2D_def, linearStrain2D_def, hjac_shift]
    rw [intralayerDensity_def, hdiv_shift, hls_shift, ← intralayerDensity_def]
    exact hdens_zero_on (x - r) hx_cell
  have hstrain_zero : ∀ x : Fin 2 → ℝ, linearStrain2D w x = 0 := by
    intro x
    have h0 := hdens_zero x
    rw [intralayerDensity_eq_bulk_shear] at h0
    have hbulk_nn : 0 ≤ ((lam + mu) / 2) * (div2D w x) ^ 2 := by positivity
    have hshear_nn : 0 ≤ mu * ((1 / 2 : ℝ) * (linearStrain2D w x 0 0 - linearStrain2D w x 1 1) ^ 2 +
        2 * (linearStrain2D w x 0 1) ^ 2) := by positivity
    have hdiv0 : div2D w x = 0 := by
      have hterm : ((lam + mu) / 2) * (div2D w x) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (by positivity))
    have hdiff0 : linearStrain2D w x 0 0 - linearStrain2D w x 1 1 = 0 := by
      have hterm : mu * ((1 / 2 : ℝ) * (linearStrain2D w x 0 0 - linearStrain2D w x 1 1) ^ 2 +
          2 * (linearStrain2D w x 0 1) ^ 2) = 0 := by linarith
      have hsum := (mul_eq_zero.mp hterm).resolve_left hshear.ne'
      have hsq : (linearStrain2D w x 0 0 - linearStrain2D w x 1 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (linearStrain2D w x 0 1)]
      exact sq_eq_zero_iff.mp hsq
    have h01 : linearStrain2D w x 0 1 = 0 := by
      have hterm : mu * ((1 / 2 : ℝ) * (linearStrain2D w x 0 0 - linearStrain2D w x 1 1) ^ 2 +
          2 * (linearStrain2D w x 0 1) ^ 2) = 0 := by linarith
      have hsum := (mul_eq_zero.mp hterm).resolve_left hshear.ne'
      have hsq : (linearStrain2D w x 0 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (linearStrain2D w x 0 0 - linearStrain2D w x 1 1)]
      exact sq_eq_zero_iff.mp hsq
    have htr : div2D w x = linearStrain2D w x 0 0 + linearStrain2D w x 1 1 := by
      simp [div2D_def, linearStrain2D_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
    have h10 : linearStrain2D w x 1 0 = 0 := by
      rw [← (linearStrain2D_isSymm w x).apply 1 0]; exact h01
    have h00 : linearStrain2D w x 0 0 = 0 := by linarith
    have h11 : linearStrain2D w x 1 1 = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  have hw_cst := eq_const_of_isPeriodic_linearStrain2D_zero hA hw_diff hw_per hstrain_zero
  have hmean_eq : (∫ _ in unitCell A_M, w 0) = 0 := by
    have hw_apply : ∀ x, u₁ x + u₂ x = w 0 := fun x ↦ by
      change w x = w 0
      exact hw_cst x
    simpa only [hw_apply] using hmean
  have hvol_pos : 0 < (volume (unitCell A_M)).toReal := by
    rw [volume_unitCell, ENNReal.toReal_ofReal (abs_nonneg _)]
    exact abs_pos.mpr hA
  rw [MeasureTheory.setIntegral_const, smul_eq_zero] at hmean_eq
  have hw0 : w 0 = 0 := hmean_eq.resolve_left hvol_pos.ne'
  ext x i
  have hwx := congrFun (hw_cst x) i
  rw [hw0, Pi.zero_apply] at hwx
  change u₁ x i + u₂ x i = 0 at hwx
  simp [Pi.neg_apply]
  linarith

/-- Bilinear weak isotropic linear-elastic stress pairing on `PeriodicVecH1`:
$\int_{\Gamma_{\mathcal{M}}} \sigma(\mathbf{u}) : \varepsilon(\boldsymbol{\eta})\,d\mathbf{x}$. -/
def latticeStressPairing (A_M : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (u η : PeriodicVecH1) : ℝ :=
  |A_M.det| * (lam * ⟪latticeDiv A_M u, latticeDiv A_M η⟫_ℝ +
    2 * mu * ∑ i : Fin 2, ∑ j : Fin 2,
      ⟪latticeStrainEntry A_M u i j, latticeStrainEntry A_M η i j⟫_ℝ)

/-- Definitional unfolding of `latticeStressPairing`. -/
theorem latticeStressPairing_def (A_M : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (u η : PeriodicVecH1) :
    latticeStressPairing A_M lam mu u η =
      |A_M.det| * (lam * ⟪latticeDiv A_M u, latticeDiv A_M η⟫_ℝ +
        2 * mu * ∑ i : Fin 2, ∑ j : Fin 2,
          ⟪latticeStrainEntry A_M u i j, latticeStrainEntry A_M η i j⟫_ℝ) := by
  rfl

/-- Additivity of `latticeStressPairing` in the first argument. -/
theorem latticeStressPairing_add_left (A_M : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (u₁ u₂ η : PeriodicVecH1) :
    latticeStressPairing A_M lam mu (u₁ + u₂) η =
      latticeStressPairing A_M lam mu u₁ η + latticeStressPairing A_M lam mu u₂ η := by
  have hdiv : latticeDiv A_M (u₁ + u₂) = latticeDiv A_M u₁ + latticeDiv A_M u₂ := by
    rw [latticeDiv_def, latticeDiv_def, latticeDiv_def,
      latticeGradEntry_add, latticeGradEntry_add]
    abel
  have hstrain : ∀ i j : Fin 2,
      latticeStrainEntry A_M (u₁ + u₂) i j =
        latticeStrainEntry A_M u₁ i j + latticeStrainEntry A_M u₂ i j := fun i j ↦ by
    rw [latticeStrainEntry_def, latticeStrainEntry_def, latticeStrainEntry_def,
      latticeGradEntry_add, latticeGradEntry_add, ← smul_add]
    congr 1; abel
  simp only [latticeStressPairing_def, hdiv, hstrain, inner_add_left, Finset.sum_add_distrib]
  ring

/-- Self-pairing equals $2 \mathcal{E}_{\mathrm{intra}}[\mathbf{u}]$. -/
theorem latticeStressPairing_self (A_M : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (u : PeriodicVecH1) :
    latticeStressPairing A_M lam mu u u = 2 * latticeIntralayerEnergy A_M lam mu u := by
  simp only [latticeStressPairing_def, latticeIntralayerEnergy_def, real_inner_self_eq_norm_sq]
  ring

/-- **Interlayer symmetry uniqueness ($W^{1,2}_0(\Gamma_{\mathcal{M}})$ formulation)**:
if $\mathbf{u}_1, \mathbf{u}_2 \in W^{1,2}_0(\Gamma_{\mathcal{M}})$ satisfy opposite weak
linear-elasticity problems for any forcing functional `F` with identical Lamé moduli
$(\lambda, \mu)$ ($\lambda + \mu \ge 0$, $\mu > 0$), then $\mathbf{u}_1 = -\mathbf{u}_2$. -/
theorem periodicVecZeroMean_eq_neg_of_weak_euler_lagrange (A_M : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A_M.det ≠ 0) {lam mu : ℝ} (hmu : 0 < mu) (hlam : 0 ≤ lam + mu)
    (F : PeriodicVecH1 → ℝ) {u₁ u₂ : PeriodicVecH1}
    (hu₁ : u₁ ∈ PeriodicVecZeroMeanH1) (hu₂ : u₂ ∈ PeriodicVecZeroMeanH1)
    (hwel₁ : ∀ η ∈ PeriodicVecZeroMeanH1, latticeStressPairing A_M lam mu u₁ η = -F η)
    (hwel₂ : ∀ η ∈ PeriodicVecZeroMeanH1, latticeStressPairing A_M lam mu u₂ η = F η) :
    u₁ = -u₂ := by
  let w : PeriodicVecH1 := u₁ + u₂
  have hw_mem : w ∈ PeriodicVecZeroMeanH1 := PeriodicVecZeroMeanH1.add_mem hu₁ hu₂
  have hsum : latticeStressPairing A_M lam mu w w = 0 := by
    rw [latticeStressPairing_add_left, hwel₁ w hw_mem, hwel₂ w hw_mem, neg_add_cancel]
  rw [latticeStressPairing_self] at hsum
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  let A' : Matrix (Fin 2) (Fin 2) ℝ := -(J * A_M)
  have hJsq : J * J = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hAM_eq : J * A' = A_M := by
    rw [show A' = -(J * A_M) from rfl, Matrix.mul_neg, ← Matrix.mul_assoc, hJsq,
      Matrix.neg_mul, neg_neg, Matrix.one_mul]
  have hA'_det : A'.det ≠ 0 := by
    have hJdet : J.det = 1 := by simp [J, Matrix.det_fin_two]
    rw [show A' = -(J * A_M) from rfl, Matrix.det_neg, Fintype.card_fin, neg_one_pow_two,
      one_mul, Matrix.det_mul, hJdet, one_mul]
    exact hA
  obtain ⟨c, hc, hcoerc⟩ := exists_coercive_latticeIntralayerEnergy A' hA'_det lam mu hmu hlam
  have hw_le := hcoerc hw_mem
  change c * ‖w‖ ^ 2 ≤ 2 * latticeIntralayerEnergy (J * A') lam mu w at hw_le
  rw [hAM_eq, hsum] at hw_le
  have hsq_le : ‖w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hw_le hc
  have hsq0 : ‖w‖ ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg ‖w‖)
  have hnorm0 : ‖w‖ = 0 := sq_eq_zero_iff.mp hsq0
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hnorm0)

/-- **Interlayer symmetry uniqueness for local minimizers of `bilayerTotalEnergy`**:
if a $C^1$ moiré-periodic displacement pair $(\mathbf{u}_1, \mathbf{u}_2)$ with identical layer
Lamé moduli $(\lambda, \mu)$ ($\lambda + \mu > 0$, $\mu > 0$) and mean-zero sum
$\int_{\Gamma_{\mathcal{M}}} (\mathbf{u}_1 + \mathbf{u}_2) = 0$ is locally minimizing along the
center-of-mass variation $(\mathbf{u}_1 + t(\mathbf{u}_1 + \mathbf{u}_2),
\mathbf{u}_2 + t(\mathbf{u}_1 + \mathbf{u}_2))$ at $t = 0$, then $\mathbf{u}_1 = -\mathbf{u}_2$. -/
theorem eq_neg_of_isLocalMin_bilayerTotalEnergy (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0)
    {lam mu : ℝ} (hbulk : 0 < lam + mu) (hshear : 0 < mu)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁_C1 : ContDiff ℝ 1 u₁) (hu₂_C1 : ContDiff ℝ 1 u₂)
    (hu₁_per : IsLatticePeriodic (moireMatrix A₁ A₂) u₁)
    (hu₂_per : IsLatticePeriodic (moireMatrix A₁ A₂) u₂)
    (hmean : ∫ x in unitCell (moireMatrix A₁ A₂), (u₁ x + u₂ x) = 0)
    (hmin : IsLocalMin (fun t : ℝ ↦ bilayerTotalEnergy A₁ A₂ lam mu lam mu Φ₁ Φ₂
      (u₁ + t • (u₁ + u₂)) (u₂ + t • (u₁ + u₂))) 0) :
    u₁ = -u₂ := by
  let η : (Fin 2 → ℝ) → (Fin 2 → ℝ) := u₁ + u₂
  have hη_C1 : ContDiff ℝ 1 η := hu₁_C1.add hu₂_C1
  have hu₁_diff : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₁ x :=
    fun x _ ↦ (hu₁_C1.differentiable one_ne_zero) x
  have hu₂_diff : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₂ x :=
    fun x _ ↦ (hu₂_C1.differentiable one_ne_zero) x
  have hη_diff : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ η x :=
    fun x _ ↦ (hη_C1.differentiable one_ne_zero) x
  have hiu₁ := (integrableOn_unitCell_of_contDiff (moireMatrix A₁ A₂) lam mu hu₁_C1).2
  have hiu₂ := (integrableOn_unitCell_of_contDiff (moireMatrix A₁ A₂) lam mu hu₂_C1).2
  obtain ⟨hη_int, hiη⟩ := integrableOn_unitCell_of_contDiff (moireMatrix A₁ A₂) lam mu hη_C1
  have hwel := weak_euler_lagrange_bilayerTotalEnergy A₁ A₂ h₁ h₂ hbulk hshear hbulk hshear
    hΦ₁_C1 hΦ₂_C1 hΦ₁_per hΦ₂_per hu₁_diff hu₂_diff hη_diff hη_diff hiu₁ hiu₂ hiη hiη
    hη_int hη_int hmin
  simp only [sub_self, mul_zero, Finset.sum_const_zero, integral_zero, add_zero] at hwel
  rw [← integral_add (integrableOn_stress_inner_strain hbulk hshear hiu₁ hiη)
    (integrableOn_stress_inner_strain hbulk hshear hiu₂ hiη)] at hwel
  exact eq_neg_of_weak_euler_lagrange_sum_periodic (moireMatrix A₁ A₂)
    (det_moireMatrix_ne_zero hM) hbulk hshear hu₁_C1 hu₂_C1 hu₁_per hu₂_per hmean hwel

/-- **Interlayer symmetry energy reduction for local minimizers**:
under the hypotheses of `eq_neg_of_isLocalMin_bilayerTotalEnergy`, the bilayer total energy
$\mathcal{E}[\mathbf{u}_1, \mathbf{u}_2]$ equals the symmetry-reduced single-displacement
energy $\mathcal{E}[\mathbf{u}_1]$. -/
theorem bilayerTotalEnergy_eq_symmBilayerEnergy_of_isLocalMin (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0)
    {lam mu : ℝ} (hbulk : 0 < lam + mu) (hshear : 0 < mu)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁_C1 : ContDiff ℝ 1 Φ₁) (hΦ₂_C1 : ContDiff ℝ 1 Φ₂)
    (hΦ₁_per : IsLatticePeriodic A₂ Φ₁) (hΦ₂_per : IsLatticePeriodic A₁ Φ₂)
    {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁_C1 : ContDiff ℝ 1 u₁) (hu₂_C1 : ContDiff ℝ 1 u₂)
    (hu₁_per : IsLatticePeriodic (moireMatrix A₁ A₂) u₁)
    (hu₂_per : IsLatticePeriodic (moireMatrix A₁ A₂) u₂)
    (hmean : ∫ x in unitCell (moireMatrix A₁ A₂), (u₁ x + u₂ x) = 0)
    (hmin : IsLocalMin (fun t : ℝ ↦ bilayerTotalEnergy A₁ A₂ lam mu lam mu Φ₁ Φ₂
      (u₁ + t • (u₁ + u₂)) (u₂ + t • (u₁ + u₂))) 0) :
    bilayerTotalEnergy A₁ A₂ lam mu lam mu Φ₁ Φ₂ u₁ u₂ =
      symmBilayerEnergy A₁ A₂ lam mu Φ₁ Φ₂ u₁ := by
  have hu : u₂ = -u₁ := by
    rw [eq_neg_of_isLocalMin_bilayerTotalEnergy A₁ A₂ h₁ h₂ hM hbulk hshear hΦ₁_C1 hΦ₂_C1
      hΦ₁_per hΦ₂_per hu₁_C1 hu₂_C1 hu₁_per hu₂_per hmean hmin, neg_neg]
  rw [hu]
  exact bilayerTotalEnergy_self_neg_eq A₁ A₂ lam mu Φ₁ Φ₂ u₁

end Papers.arxiv_2211_12274

end

