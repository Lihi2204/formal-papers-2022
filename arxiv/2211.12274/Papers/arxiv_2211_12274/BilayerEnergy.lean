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

public import Papers.arxiv_2211_12274.Geometry
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuum Bilayer Elastic Energy and Interlayer Symmetry

Formalization of Sections 2.3, 2.4, and 2.5 (energy functional and interlayer symmetry reduction)
of Cazeaux, Clark, Engelke, Kim, and Luskin, "Relaxation and domain wall structure of bilayer
moiré systems" (`arXiv:2211.12274v2`), under standard Lean axioms. The Gateaux derivatives, weak
Euler--Lagrange variational identities, and linear-elasticity uniqueness $\mathbf{u}_1 =
-\mathbf{u}_2$ are formalized in `Papers.arxiv_2211_12274.BilayerEulerLagrange`.

## Main declarations

* `frobInner2D`, `symmStrainMat`, `jacobianMatrix2D`, `div2D`, `linearStrain2D`: planar $2 \times 2$
  Frobenius inner product, matrix symmetrization, Jacobian, divergence, and linearized strain.
* `intralayerDensity`, `intralayerEnergy`, `unrelaxedMisfitDensity`, `interlayerMisfitEnergy`,
  `bilayerTotalEnergy`: isotropic linear-elastic intralayer energy, GSFE interlayer misfit energy
  over $\Gamma_{\mathcal{M}}$, and total continuum bilayer energy $\mathcal{E}[\mathbf{u}_1,
  \mathbf{u}_2]$.
* `intralayerDensity_neg`, `intralayerEnergy_neg`, `bilayerTotalEnergy_symm`,
  `intralayerDensity_add_parallelogram`, `intralayerEnergy_add_parallelogram`, `symmBilayerEnergy`,
  `bilayerTotalEnergy_self_neg_eq`, `bilayerTotalEnergy_parallelogram_split`,
  `symmBilayerEnergy_le_bilayerTotalEnergy`: interlayer exchange symmetry, parallelogram mode
  decomposition, and reduction to $\mathcal{E}[\mathbf{u}] =
  2\mathcal{E}_{\mathrm{intra}}[\mathbf{u}] + \mathcal{E}_{\mathrm{inter}}[2\mathbf{u}]$.

## Source correspondence

* Section 2.3: `unrelaxedMisfitDensity`, `isLatticePeriodic_unrelaxedMisfitDensity`.
* Section 2.4 (Eq. (5)--(6)): `frobInner2D`, `symmStrainMat`, `jacobianMatrix2D`, `div2D`,
  `linearStrain2D`, `intralayerDensity`, `intralayerEnergy`, `interlayerMisfitEnergy`,
  `bilayerTotalEnergy`.
* Section 2.5 (Eq. (7)--(8)): `intralayerDensity_neg`, `intralayerEnergy_neg`,
  `bilayerTotalEnergy_symm`, `intralayerDensity_add_parallelogram`,
  `intralayerEnergy_add_parallelogram`, `symmBilayerEnergy`, `bilayerTotalEnergy_self_neg_eq`,
  `bilayerTotalEnergy_parallelogram_split`, `symmBilayerEnergy_le_bilayerTotalEnergy`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_12274

open MeasureTheory

/-! ### 1. Planar Continuum Strain, Divergence, and Frobenius Inner Product -/

/-- Frobenius inner product $M : N = \sum_{i,j=0}^1 M_{ij} N_{ij}$ on $2 \times 2$ matrices. -/
@[expose] def frobInner2D (M N : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, M i j * N i j

/-- Definitional unfolding of `frobInner2D`. -/
theorem frobInner2D_def (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner2D M N = ∑ i : Fin 2, ∑ j : Fin 2, M i j * N i j :=
  rfl

/-- Explicit entrywise expansion of `frobInner2D`. -/
theorem frobInner2D_explicit (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner2D M N = M 0 0 * N 0 0 + M 0 1 * N 0 1 + M 1 0 * N 1 0 + M 1 1 * N 1 1 := by
  simp [frobInner2D, Fin.sum_univ_two]; ring

/-- Symmetry of `frobInner2D`. -/
theorem frobInner2D_comm (M N : Matrix (Fin 2) (Fin 2) ℝ) : frobInner2D M N = frobInner2D N M := by
  simp only [frobInner2D_explicit]; ring

/-- Nonnegativity of $M : M \ge 0$. -/
theorem frobInner2D_self_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ frobInner2D M M := by
  simp only [frobInner2D_explicit, ← sq]; positivity

/-- Right zero annihilation for `frobInner2D`. -/
@[simp] theorem frobInner2D_zero_right (M : Matrix (Fin 2) (Fin 2) ℝ) : frobInner2D M 0 = 0 := by
  simp [frobInner2D_explicit]

/-- Left negation linearity of `frobInner2D`. -/
@[simp] theorem frobInner2D_neg_left (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner2D (-M) N = -frobInner2D M N := by
  simp only [frobInner2D_explicit, Matrix.neg_apply]; ring

/-- Right negation linearity of `frobInner2D`. -/
@[simp] theorem frobInner2D_neg_right (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner2D M (-N) = -frobInner2D M N := by
  simp only [frobInner2D_explicit, Matrix.neg_apply]; ring

/-- Left additivity of `frobInner2D`. -/
theorem frobInner2D_add_left (M₁ M₂ N : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner2D (M₁ + M₂) N = frobInner2D M₁ N + frobInner2D M₂ N := by
  simp only [frobInner2D_explicit, Matrix.add_apply]; ring

/-- Left scalar multiplication compatibility of `frobInner2D`. -/
@[simp] theorem frobInner2D_smul_left (c : ℝ) (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner2D (c • M) N = c * frobInner2D M N := by
  simp only [frobInner2D_explicit, Matrix.smul_apply, smul_eq_mul]; ring

/-- Right scalar multiplication compatibility of `frobInner2D`. -/
@[simp] theorem frobInner2D_smul_right (c : ℝ) (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner2D M (c • N) = c * frobInner2D M N := by
  simp only [frobInner2D_explicit, Matrix.smul_apply, smul_eq_mul]; ring

/-- Frobenius inner product with the identity matrix equals the matrix trace. -/
@[simp] theorem frobInner2D_one_left (M : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner2D 1 M = M.trace := by
  simp [frobInner2D_explicit, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- Parallelogram identity for `frobInner2D`. -/
theorem frobInner2D_parallelogram (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner2D (M - N) (M - N) + frobInner2D (M + N) (M + N) =
      2 * frobInner2D M M + 2 * frobInner2D N N := by
  simp only [frobInner2D_explicit, Matrix.sub_apply, Matrix.add_apply]; ring

/-- Symmetric part $\frac{1}{2}(M + M^{\mathsf{T}})$ of a $2 \times 2$ real matrix $M$. -/
@[expose] def symmStrainMat (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (M + M.transpose)

/-- Definitional unfolding of `symmStrainMat`. -/
theorem symmStrainMat_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symmStrainMat M = (1 / 2 : ℝ) • (M + M.transpose) :=
  rfl

/-- Entrywise formula for `symmStrainMat`. -/
@[simp] theorem symmStrainMat_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    symmStrainMat M i j = (1 / 2 : ℝ) * (M i j + M j i) := by
  simp [symmStrainMat]

/-- Symmetry of `symmStrainMat M`. -/
theorem symmStrainMat_isSymm (M : Matrix (Fin 2) (Fin 2) ℝ) : (symmStrainMat M).IsSymm := by
  ext i j; simp [add_comm]

/-- Negation linearity of `symmStrainMat`. -/
@[simp] theorem symmStrainMat_neg (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symmStrainMat (-M) = -symmStrainMat M := by
  ext i j; simp; ring

/-- Additivity of `symmStrainMat`. -/
theorem symmStrainMat_add (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    symmStrainMat (M + N) = symmStrainMat M + symmStrainMat N := by
  ext i j; simp; ring

/-- Scalar multiplication compatibility of `symmStrainMat`. -/
@[simp] theorem symmStrainMat_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    symmStrainMat (c • M) = c • symmStrainMat M := by
  ext i j; simp; ring

/-- Contraction of a symmetric matrix $S$ with $\mathrm{symmStrainMat}(M)$ equals $S : M$. -/
theorem frobInner2D_symmStrainMat_right {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner2D S (symmStrainMat M) = frobInner2D S M := by
  simp only [frobInner2D_explicit, symmStrainMat_apply, (hS.apply 1 0).symm]; ring

/-- Spatial Jacobian matrix $(\nabla \mathbf{u}(\mathbf{x}))_{ij} = \partial_j u_i(\mathbf{x})$
of $\mathbf{u} : \mathbb{R}^2 \to \mathbb{R}^2$. -/
@[expose] def jacobianMatrix2D (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (Pi.single j 1)

/-- Definitional unfolding of `jacobianMatrix2D`. -/
theorem jacobianMatrix2D_def (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    jacobianMatrix2D u x = Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ u y i) x (Pi.single j 1) :=
  rfl

/-- Entrywise formula for `jacobianMatrix2D`. -/
@[simp] theorem jacobianMatrix2D_apply (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ)
    (i j : Fin 2) : jacobianMatrix2D u x i j = fderiv ℝ (fun y ↦ u y i) x (Pi.single j 1) :=
  rfl

/-- Planar divergence
$\mathrm{div}\, \mathbf{u}(\mathbf{x}) = \mathrm{tr}(\nabla \mathbf{u}(\mathbf{x}))$. -/
@[expose] def div2D (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  (jacobianMatrix2D u x).trace

/-- Definitional unfolding of `div2D`. -/
theorem div2D_def (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    div2D u x = (jacobianMatrix2D u x).trace :=
  rfl

/-- Linearized Cauchy strain tensor
$\varepsilon(\mathbf{u})(\mathbf{x}) = \frac{1}{2}(\nabla \mathbf{u}(\mathbf{x}) +
\nabla \mathbf{u}(\mathbf{x})^{\mathsf{T}})$. -/
@[expose] def linearStrain2D (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  symmStrainMat (jacobianMatrix2D u x)

/-- Definitional unfolding of `linearStrain2D`. -/
theorem linearStrain2D_def (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    linearStrain2D u x = symmStrainMat (jacobianMatrix2D u x) :=
  rfl

/-- Symmetry of `linearStrain2D u x`. -/
theorem linearStrain2D_isSymm (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    (linearStrain2D u x).IsSymm :=
  symmStrainMat_isSymm (jacobianMatrix2D u x)

/-- Negation linearity of `jacobianMatrix2D`. -/
theorem jacobianMatrix2D_neg (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    jacobianMatrix2D (-u) x = -jacobianMatrix2D u x := by
  ext i j
  change fderiv ℝ (-(fun y ↦ u y i)) x (Pi.single j 1) =
    -(fderiv ℝ (fun y ↦ u y i) x (Pi.single j 1))
  rw [fderiv_neg]
  rfl

/-- Additivity of `jacobianMatrix2D`. -/
theorem jacobianMatrix2D_add {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    jacobianMatrix2D (u₁ + u₂) x = jacobianMatrix2D u₁ x + jacobianMatrix2D u₂ x := by
  ext i j
  change fderiv ℝ ((fun y ↦ u₁ y i) + (fun y ↦ u₂ y i)) x (Pi.single j 1) =
    fderiv ℝ (fun y ↦ u₁ y i) x (Pi.single j 1) +
      fderiv ℝ (fun y ↦ u₂ y i) x (Pi.single j 1)
  rw [fderiv_add (differentiableAt_pi.mp hu₁ i) (differentiableAt_pi.mp hu₂ i)]
  rfl

/-- Scalar multiplication compatibility of `jacobianMatrix2D`. -/
theorem jacobianMatrix2D_smul (c : ℝ) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hu : DifferentiableAt ℝ u x) : jacobianMatrix2D (c • u) x = c • jacobianMatrix2D u x := by
  ext i j
  change fderiv ℝ (c • (fun y ↦ u y i)) x (Pi.single j 1) =
    c * fderiv ℝ (fun y ↦ u y i) x (Pi.single j 1)
  rw [fderiv_const_smul (differentiableAt_pi.mp hu i)]
  rfl

/-- Negation linearity of `div2D`. -/
theorem div2D_neg (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    div2D (-u) x = -div2D u x := by
  rw [div2D, jacobianMatrix2D_neg u x, Matrix.trace_neg, div2D]

/-- Additivity of `div2D`. -/
theorem div2D_add {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    div2D (u₁ + u₂) x = div2D u₁ x + div2D u₂ x := by
  rw [div2D, jacobianMatrix2D_add hu₁ hu₂, Matrix.trace_add, div2D, div2D]

/-- Scalar multiplication compatibility of `div2D`. -/
theorem div2D_smul (c : ℝ) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hu : DifferentiableAt ℝ u x) : div2D (c • u) x = c * div2D u x := by
  rw [div2D, jacobianMatrix2D_smul c hu, Matrix.trace_smul, smul_eq_mul, div2D]

/-- Negation linearity of `linearStrain2D`. -/
theorem linearStrain2D_neg (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    linearStrain2D (-u) x = -linearStrain2D u x := by
  rw [linearStrain2D, jacobianMatrix2D_neg u x, symmStrainMat_neg, linearStrain2D]

/-- Additivity of `linearStrain2D`. -/
theorem linearStrain2D_add {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    linearStrain2D (u₁ + u₂) x = linearStrain2D u₁ x + linearStrain2D u₂ x := by
  rw [linearStrain2D, jacobianMatrix2D_add hu₁ hu₂, symmStrainMat_add, linearStrain2D,
    linearStrain2D]

/-- Scalar multiplication compatibility of `linearStrain2D`. -/
theorem linearStrain2D_smul (c : ℝ) {u : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hu : DifferentiableAt ℝ u x) : linearStrain2D (c • u) x = c • linearStrain2D u x := by
  rw [linearStrain2D, jacobianMatrix2D_smul c hu, symmStrainMat_smul, linearStrain2D]

/-- Linearized strain of the zero displacement vanishes identically. -/
@[simp] theorem linearStrain2D_zero (x : Fin 2 → ℝ) :
    linearStrain2D (0 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) x = 0 := by
  ext i j; simp [linearStrain2D, jacobianMatrix2D]

/-! ### 2. Unit-Cell Measurability, Intralayer Energy, and Interlayer Misfit Energy -/

private def unitBox2D : Set (Fin 2 → ℝ) := {s | ∀ i, 0 ≤ s i ∧ s i < 1}

private theorem unitBox2D_eq_pi :
    unitBox2D = Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1 := by
  ext s; simp [unitBox2D]

private theorem unitCell_eq_image_toLin' (A : Matrix (Fin 2) (Fin 2) ℝ) :
    unitCell A = (Matrix.toLin' A) '' unitBox2D := by
  rw [unitCell_def]
  ext x
  simp [unitBox2D, eq_comm]

/-- Lebesgue measure of `unitCell A` equals $\mathrm{ENNReal.ofReal}\,|\det A|$. -/
theorem volume_unitCell (A : Matrix (Fin 2) (Fin 2) ℝ) :
    volume (unitCell A) = ENNReal.ofReal |A.det| := by
  have hbox : volume unitBox2D = 1 := by rw [unitBox2D_eq_pi, Real.volume_pi_Ico]; simp
  rw [unitCell_eq_image_toLin', Measure.addHaar_image_linearMap, hbox, mul_one,
    LinearMap.det_toLin']

/-- Every fundamental unit cell `unitCell A` has finite Lebesgue measure. -/
theorem measure_unitCell_lt_top (A : Matrix (Fin 2) (Fin 2) ℝ) : volume (unitCell A) < ⊤ :=
  volume_unitCell A ▸ ENNReal.ofReal_lt_top

/-- Every fundamental unit cell `unitCell A` is null-measurable. -/
theorem nullMeasurableSet_unitCell (A : Matrix (Fin 2) (Fin 2) ℝ) :
    NullMeasurableSet (unitCell A) volume := by
  rcases eq_or_ne A.det 0 with h0 | hne
  · refine NullMeasurableSet.of_null ?_
    rw [volume_unitCell, h0, abs_zero, ENNReal.ofReal_zero]
  · have hlin : LinearMap.det (Matrix.toLin' A) ≠ 0 := by rwa [LinearMap.det_toLin']
    let e := (LinearMap.equivOfDetNeZero (Matrix.toLin' A) hlin).toContinuousLinearEquiv
    have hm : MeasurableSet unitBox2D :=
      unitBox2D_eq_pi ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    rw [unitCell_eq_image_toLin']
    exact (e.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hm).nullMeasurableSet

private theorem measurable_jacobianMatrix2D_entry (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (i j : Fin 2) :
    Measurable fun x ↦ jacobianMatrix2D u x i j :=
  (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.measurable.comp
    (measurable_fderiv ℝ (fun y ↦ u y i))

private theorem measurable_div2D (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : Measurable (div2D u) := by
  have h : div2D u = fun x ↦ jacobianMatrix2D u x 0 0 + jacobianMatrix2D u x 1 1 := by
    ext x; simp [div2D, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  exact h ▸ (measurable_jacobianMatrix2D_entry u 0 0).add (measurable_jacobianMatrix2D_entry u 1 1)

private theorem measurable_frobInner2D_linearStrain2D (u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    Measurable fun x ↦ frobInner2D (linearStrain2D u₁ x) (linearStrain2D u₂ x) := by
  have hls : ∀ (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (i j : Fin 2),
      Measurable fun x ↦ linearStrain2D u x i j := fun u i j ↦ by
    simp_rw [linearStrain2D, symmStrainMat_apply]
    exact ((measurable_jacobianMatrix2D_entry u i j).add
      (measurable_jacobianMatrix2D_entry u j i)).const_mul _
  simp_rw [frobInner2D_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      by simpa only [Pi.mul_def] using (hls u₁ i j).mul (hls u₂ i j)

/-- Isotropic planar linear-elastic intralayer energy density
$\frac{\lambda}{2} (\mathrm{div}\, \mathbf{u}(\mathbf{x}))^2 +
\mu \, \varepsilon(\mathbf{u})(\mathbf{x}) : \varepsilon(\mathbf{u})(\mathbf{x})$. -/
@[expose] def intralayerDensity (lam mu : ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ :=
  (lam / 2) * (div2D u x) ^ 2 + mu * frobInner2D (linearStrain2D u x) (linearStrain2D u x)

/-- Definitional unfolding of `intralayerDensity`. -/
theorem intralayerDensity_def (lam mu : ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    intralayerDensity lam mu u x =
      (lam / 2) * (div2D u x) ^ 2 + mu * frobInner2D (linearStrain2D u x) (linearStrain2D u x) :=
  rfl

/-- Intralayer energy density of the zero displacement vanishes identically. -/
@[simp] theorem intralayerDensity_zero (lam mu : ℝ) :
    intralayerDensity lam mu (0 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = 0 := by
  ext x
  have hd : div2D (0 : (Fin 2 → ℝ) → (Fin 2 → ℝ)) x = 0 := by
    simp [div2D, jacobianMatrix2D, Matrix.trace, Matrix.diag]
  simp [intralayerDensity, hd]

/-- Measurability of `intralayerDensity lam mu u`. -/
theorem measurable_intralayerDensity (lam mu : ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    Measurable (intralayerDensity lam mu u) :=
  ((measurable_div2D u).pow_const 2 |>.const_mul (lam / 2)).add
    ((measurable_frobInner2D_linearStrain2D u u).const_mul mu)

private theorem div2D_eq_trace_linearStrain2D (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    div2D u x = linearStrain2D u x 0 0 + linearStrain2D u x 1 1 := by
  simp [div2D, linearStrain2D, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring

/-- Bulk--shear decomposition of the isotropic intralayer elastic density. -/
theorem intralayerDensity_eq_bulk_shear (lam mu : ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (x : Fin 2 → ℝ) :
    intralayerDensity lam mu u x =
      ((lam + mu) / 2) * (div2D u x) ^ 2 +
        mu * ((1 / 2 : ℝ) * (linearStrain2D u x 0 0 - linearStrain2D u x 1 1) ^ 2 +
          2 * (linearStrain2D u x 0 1) ^ 2) := by
  have hsymm := ((linearStrain2D_isSymm u x).apply 1 0).symm
  rw [intralayerDensity, frobInner2D_explicit, hsymm, div2D_eq_trace_linearStrain2D]; ring

/-- Pointwise nonnegativity of `intralayerDensity lam mu u x` when $\lambda + \mu \ge 0$ and
$\mu \ge 0$. -/
theorem intralayerDensity_nonneg {lam mu : ℝ} (hbulk : 0 ≤ lam + mu) (hshear : 0 ≤ mu)
    (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : 0 ≤ intralayerDensity lam mu u x := by
  rw [intralayerDensity_eq_bulk_shear]; positivity

/-- Intralayer elastic strain energy $\mathcal{E}_{\mathrm{intra}}[\mathbf{u}] =
\int_{\Gamma_{\mathcal{M}}} \left( \frac{\lambda}{2} (\mathrm{div}\, \mathbf{u})^2 +
\mu \, \varepsilon(\mathbf{u}) : \varepsilon(\mathbf{u}) \right) d\mathbf{x}$. -/
@[expose] def intralayerEnergy (A_M : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ :=
  ∫ x in unitCell A_M, intralayerDensity lam mu u x

/-- Definitional unfolding of `intralayerEnergy`. -/
theorem intralayerEnergy_def (A_M : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    intralayerEnergy A_M lam mu u = ∫ x in unitCell A_M, intralayerDensity lam mu u x :=
  rfl

/-- Nonnegativity of `intralayerEnergy` when $\lambda + \mu \ge 0$ and $\mu \ge 0$. -/
theorem intralayerEnergy_nonneg (A_M : Matrix (Fin 2) (Fin 2) ℝ) {lam mu : ℝ}
    (hbulk : 0 ≤ lam + mu) (hshear : 0 ≤ mu) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    0 ≤ intralayerEnergy A_M lam mu u :=
  integral_nonneg fun x ↦ intralayerDensity_nonneg hbulk hshear u x

/-- Unrelaxed pointwise interlayer generalized stacking fault energy (GSFE) density
$\frac{1}{2} \left( \Phi_1(\mathbf{b}_{1 \to 2}^{\mathrm{lin}}(\mathbf{x})) +
\Phi_2(\mathbf{b}_{2 \to 1}^{\mathrm{lin}}(\mathbf{x})) \right)$. -/
@[expose] def unrelaxedMisfitDensity (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ)
    (x : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Φ₁ (disregistryLin12 A₁ A₂ x) + Φ₂ (disregistryLin21 A₁ A₂ x))

/-- Definitional unfolding of `unrelaxedMisfitDensity`. -/
theorem unrelaxedMisfitDensity_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ)
    (x : Fin 2 → ℝ) :
    unrelaxedMisfitDensity A₁ A₂ Φ₁ Φ₂ x =
      (1 / 2 : ℝ) * (Φ₁ (disregistryLin12 A₁ A₂ x) + Φ₂ (disregistryLin21 A₁ A₂ x)) :=
  rfl

/-- Relaxed interlayer misfit energy $\mathcal{E}_{\mathrm{inter}}[\mathbf{v}] =
\frac{1}{2} \int_{\Gamma_{\mathcal{M}}} \left(
\Phi_1(\mathbf{b}_{1 \to 2}^{\mathrm{lin}}(\mathbf{x}) + \mathbf{v}(\mathbf{x})) +
\Phi_2(\mathbf{b}_{2 \to 1}^{\mathrm{lin}}(\mathbf{x}) - \mathbf{v}(\mathbf{x}))
\right) d\mathbf{x}$ for relative displacement $\mathbf{v} = \mathbf{u}_1 - \mathbf{u}_2$. -/
@[expose] def interlayerMisfitEnergy (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ)
    (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ :=
  ∫ x in unitCell (moireMatrix A₁ A₂),
    (1 / 2 : ℝ) * (Φ₁ (disregistryLin12 A₁ A₂ x + v x) + Φ₂ (disregistryLin21 A₁ A₂ x - v x))

/-- Definitional unfolding of `interlayerMisfitEnergy`. -/
theorem interlayerMisfitEnergy_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ)
    (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    interlayerMisfitEnergy A₁ A₂ Φ₁ Φ₂ v =
      ∫ x in unitCell (moireMatrix A₁ A₂),
        (1 / 2 : ℝ) *
          (Φ₁ (disregistryLin12 A₁ A₂ x + v x) + Φ₂ (disregistryLin21 A₁ A₂ x - v x)) :=
  rfl

/-- At $\mathbf{v} = \mathbf{0}$, `interlayerMisfitEnergy` integrates `unrelaxedMisfitDensity`. -/
theorem interlayerMisfitEnergy_zero (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ) :
    interlayerMisfitEnergy A₁ A₂ Φ₁ Φ₂ 0 =
      ∫ x in unitCell (moireMatrix A₁ A₂), unrelaxedMisfitDensity A₁ A₂ Φ₁ Φ₂ x := by
  simp [interlayerMisfitEnergy, unrelaxedMisfitDensity]

/-- If $\Phi_1$ is $\mathcal{R}_2$-periodic and $\Phi_2$ is $\mathcal{R}_1$-periodic, then
`unrelaxedMisfitDensity` is $\mathcal{R}_{\mathcal{M}}$-periodic on the moiré lattice. -/
theorem isLatticePeriodic_unrelaxedMisfitDensity {A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (h₁ : A₁.det ≠ 0) (h₂ : A₂.det ≠ 0) (hM : (A₁⁻¹ - A₂⁻¹).det ≠ 0)
    {Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ} (hΦ₁ : IsLatticePeriodic A₂ Φ₁)
    (hΦ₂ : IsLatticePeriodic A₁ Φ₂) :
    IsLatticePeriodic (moireMatrix A₁ A₂) (unrelaxedMisfitDensity A₁ A₂ Φ₁ Φ₂) := by
  intro x r hr
  rw [unrelaxedMisfitDensity, map_add, map_add,
    hΦ₁ _ _ (disregistryLin12_moireLattice_mem A₁ A₂ h₂ hM hr),
    hΦ₂ _ _ (disregistryLin21_moireLattice_mem A₁ A₂ h₁ hM hr)]
  rfl

/-- Total continuum bilayer elastic energy $\mathcal{E}[\mathbf{u}_1, \mathbf{u}_2] =
\mathcal{E}^1_{\mathrm{intra}}[\mathbf{u}_1] + \mathcal{E}^2_{\mathrm{intra}}[\mathbf{u}_2] +
\mathcal{E}_{\mathrm{inter}}[\mathbf{u}_1 - \mathbf{u}_2]$. -/
@[expose] def bilayerTotalEnergy (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ mu₁ lam₂ mu₂ : ℝ)
    (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ) (u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ :=
  intralayerEnergy (moireMatrix A₁ A₂) lam₁ mu₁ u₁ +
    intralayerEnergy (moireMatrix A₁ A₂) lam₂ mu₂ u₂ +
    interlayerMisfitEnergy A₁ A₂ Φ₁ Φ₂ (u₁ - u₂)

/-- Definitional unfolding of `bilayerTotalEnergy`. -/
theorem bilayerTotalEnergy_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ mu₁ lam₂ mu₂ : ℝ)
    (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ) (u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    bilayerTotalEnergy A₁ A₂ lam₁ mu₁ lam₂ mu₂ Φ₁ Φ₂ u₁ u₂ =
      intralayerEnergy (moireMatrix A₁ A₂) lam₁ mu₁ u₁ +
        intralayerEnergy (moireMatrix A₁ A₂) lam₂ mu₂ u₂ +
        interlayerMisfitEnergy A₁ A₂ Φ₁ Φ₂ (u₁ - u₂) :=
  rfl

/-! ### 3. Interlayer Symmetry and Single-Displacement Reduction -/

/-- Pointwise parity invariance of `intralayerDensity` under $\mathbf{u} \mapsto -\mathbf{u}$. -/
theorem intralayerDensity_neg (lam mu : ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    intralayerDensity lam mu (-u) x = intralayerDensity lam mu u x := by
  simp [intralayerDensity, div2D_neg u x, linearStrain2D_neg u x]

/-- Parity invariance $\mathcal{E}_{\mathrm{intra}}[-\mathbf{u}] =
\mathcal{E}_{\mathrm{intra}}[\mathbf{u}]$. -/
theorem intralayerEnergy_neg (A_M : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    intralayerEnergy A_M lam mu (-u) = intralayerEnergy A_M lam mu u := by
  simp only [intralayerEnergy, intralayerDensity_neg]

/-- Interlayer exchange symmetry $\mathcal{E}[-\mathbf{u}_2, -\mathbf{u}_1] =
\mathcal{E}[\mathbf{u}_1, \mathbf{u}_2]$ for identical layer Lamé moduli $(\lambda, \mu)$. -/
theorem bilayerTotalEnergy_symm (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ) (u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    bilayerTotalEnergy A₁ A₂ lam mu lam mu Φ₁ Φ₂ (-u₂) (-u₁) =
      bilayerTotalEnergy A₁ A₂ lam mu lam mu Φ₁ Φ₂ u₁ u₂ := by
  simp only [bilayerTotalEnergy, intralayerEnergy_neg]
  have hv : -u₂ - (-u₁) = u₁ - u₂ := by ext x i; simp; ring
  rw [hv]; ring

/-- Pointwise parallelogram identity for the isotropic intralayer energy density. -/
theorem intralayerDensity_add_parallelogram (lam mu : ℝ)
    {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    intralayerDensity lam mu u₁ x + intralayerDensity lam mu u₂ x =
      2 * intralayerDensity lam mu ((1 / 2 : ℝ) • (u₁ - u₂)) x +
        2 * intralayerDensity lam mu ((1 / 2 : ℝ) • (u₁ + u₂)) x := by
  have hsub : DifferentiableAt ℝ (u₁ - u₂) x := hu₁.sub hu₂
  have hadd : DifferentiableAt ℝ (u₁ + u₂) x := hu₁.add hu₂
  have hd_sub : div2D (u₁ - u₂) x = div2D u₁ x - div2D u₂ x := by
    simpa [sub_eq_add_neg, div2D_neg u₂ x] using div2D_add hu₁ hu₂.neg
  have hs_sub : linearStrain2D (u₁ - u₂) x = linearStrain2D u₁ x - linearStrain2D u₂ x := by
    simpa [sub_eq_add_neg, linearStrain2D_neg u₂ x] using linearStrain2D_add hu₁ hu₂.neg
  simp only [intralayerDensity, div2D_smul _ hsub, div2D_smul _ hadd, hd_sub, div2D_add hu₁ hu₂,
    linearStrain2D_smul _ hsub, linearStrain2D_smul _ hadd, hs_sub, linearStrain2D_add hu₁ hu₂,
    frobInner2D_smul_left, frobInner2D_smul_right]
  have hpar := frobInner2D_parallelogram (linearStrain2D u₁ x) (linearStrain2D u₂ x)
  have h1 : mu * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) *
      frobInner2D (linearStrain2D u₁ x - linearStrain2D u₂ x)
        (linearStrain2D u₁ x - linearStrain2D u₂ x))) +
      mu * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) *
        frobInner2D (linearStrain2D u₁ x + linearStrain2D u₂ x)
          (linearStrain2D u₁ x + linearStrain2D u₂ x))) =
      (mu / 2) * frobInner2D (linearStrain2D u₁ x) (linearStrain2D u₁ x) +
        (mu / 2) * frobInner2D (linearStrain2D u₂ x) (linearStrain2D u₂ x) := by
    linear_combination (mu / 4) * hpar
  linarith [show (lam / 2) * (div2D u₁ x) ^ 2 + (lam / 2) * (div2D u₂ x) ^ 2 =
    2 * ((lam / 2) * ((1 / 2 : ℝ) * (div2D u₁ x - div2D u₂ x)) ^ 2) +
      2 * ((lam / 2) * ((1 / 2 : ℝ) * (div2D u₁ x + div2D u₂ x)) ^ 2) by ring]

/-- Parallelogram decomposition of `intralayerEnergy` for nonnegative bulk and shear moduli
$\lambda + \mu \ge 0$, $\mu \ge 0$. -/
theorem intralayerEnergy_add_parallelogram (A_M : Matrix (Fin 2) (Fin 2) ℝ)
    {lam mu : ℝ} (hbulk : 0 ≤ lam + mu) (hshear : 0 ≤ mu)
    {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁ : ∀ x ∈ unitCell A_M, DifferentiableAt ℝ u₁ x)
    (hu₂ : ∀ x ∈ unitCell A_M, DifferentiableAt ℝ u₂ x)
    (hi₁ : IntegrableOn (intralayerDensity lam mu u₁) (unitCell A_M))
    (hi₂ : IntegrableOn (intralayerDensity lam mu u₂) (unitCell A_M)) :
    intralayerEnergy A_M lam mu u₁ + intralayerEnergy A_M lam mu u₂ =
      2 * intralayerEnergy A_M lam mu ((1 / 2 : ℝ) • (u₁ - u₂)) +
        2 * intralayerEnergy A_M lam mu ((1 / 2 : ℝ) • (u₁ + u₂)) := by
  have hae : ∀ᵐ x ∂volume.restrict (unitCell A_M), x ∈ unitCell A_M :=
    ae_restrict_mem₀ (nullMeasurableSet_unitCell A_M)
  have hsum_int : IntegrableOn
      (fun x ↦ (1 / 2 : ℝ) * (intralayerDensity lam mu u₁ x + intralayerDensity lam mu u₂ x))
      (unitCell A_M) := (hi₁.add hi₂).const_mul (1 / 2)
  have hi_sub :
      IntegrableOn (intralayerDensity lam mu ((1 / 2 : ℝ) • (u₁ - u₂))) (unitCell A_M) := by
    refine hsum_int.mono'
      (measurable_intralayerDensity lam mu _).aestronglyMeasurable (hae.mono fun x hx ↦ ?_)
    have h0 := intralayerDensity_nonneg hbulk hshear ((1 / 2 : ℝ) • (u₁ - u₂)) x
    have h1 := intralayerDensity_nonneg hbulk hshear ((1 / 2 : ℝ) • (u₁ + u₂)) x
    have hpar := intralayerDensity_add_parallelogram lam mu (hu₁ x hx) (hu₂ x hx)
    rw [Real.norm_of_nonneg h0]; linarith
  have hi_add :
      IntegrableOn (intralayerDensity lam mu ((1 / 2 : ℝ) • (u₁ + u₂))) (unitCell A_M) := by
    refine hsum_int.mono'
      (measurable_intralayerDensity lam mu _).aestronglyMeasurable (hae.mono fun x hx ↦ ?_)
    have h0 := intralayerDensity_nonneg hbulk hshear ((1 / 2 : ℝ) • (u₁ - u₂)) x
    have h1 := intralayerDensity_nonneg hbulk hshear ((1 / 2 : ℝ) • (u₁ + u₂)) x
    have hpar := intralayerDensity_add_parallelogram lam mu (hu₁ x hx) (hu₂ x hx)
    rw [Real.norm_of_nonneg h1]; linarith
  simp only [intralayerEnergy]
  rw [← integral_add hi₁ hi₂, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi_sub.const_mul 2) (hi_add.const_mul 2)]
  exact MeasureTheory.setIntegral_congr_fun₀ (nullMeasurableSet_unitCell A_M)
    fun x hx ↦ intralayerDensity_add_parallelogram lam mu (hu₁ x hx) (hu₂ x hx)

/-- Symmetry-reduced single-displacement bilayer energy
$\mathcal{E}[\mathbf{u}] = 2\mathcal{E}_{\mathrm{intra}}[\mathbf{u}] +
\mathcal{E}_{\mathrm{inter}}[2\mathbf{u}]$. -/
@[expose] def symmBilayerEnergy (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) : ℝ :=
  2 * intralayerEnergy (moireMatrix A₁ A₂) lam mu u +
    interlayerMisfitEnergy A₁ A₂ Φ₁ Φ₂ ((2 : ℝ) • u)

/-- Definitional unfolding of `symmBilayerEnergy`. -/
theorem symmBilayerEnergy_def (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    symmBilayerEnergy A₁ A₂ lam mu Φ₁ Φ₂ u =
      2 * intralayerEnergy (moireMatrix A₁ A₂) lam mu u +
        interlayerMisfitEnergy A₁ A₂ Φ₁ Φ₂ ((2 : ℝ) • u) :=
  rfl

/-- Reduction $\mathcal{E}[\mathbf{u}, -\mathbf{u}] = \mathcal{E}[\mathbf{u}]$ on antisymmetric
pairs. -/
theorem bilayerTotalEnergy_self_neg_eq (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (lam mu : ℝ)
    (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ) (u : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    bilayerTotalEnergy A₁ A₂ lam mu lam mu Φ₁ Φ₂ u (-u) =
      symmBilayerEnergy A₁ A₂ lam mu Φ₁ Φ₂ u := by
  simp only [bilayerTotalEnergy, symmBilayerEnergy, intralayerEnergy_neg]
  have hv : u - (-u) = (2 : ℝ) • u := by ext x i; simp [two_mul]
  rw [hv, two_mul]

/-- Orthogonal decomposition of the total bilayer energy into antisymmetric interlayer modes
$\frac{1}{2}(\mathbf{u}_1 - \mathbf{u}_2)$ and symmetric center-of-mass modes
$\frac{1}{2}(\mathbf{u}_1 + \mathbf{u}_2)$. -/
theorem bilayerTotalEnergy_parallelogram_split (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    {lam mu : ℝ} (hbulk : 0 ≤ lam + mu) (hshear : 0 ≤ mu) (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ)
    {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₁ x)
    (hu₂ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₂ x)
    (hi₁ : IntegrableOn (intralayerDensity lam mu u₁) (unitCell (moireMatrix A₁ A₂)))
    (hi₂ : IntegrableOn (intralayerDensity lam mu u₂) (unitCell (moireMatrix A₁ A₂))) :
    bilayerTotalEnergy A₁ A₂ lam mu lam mu Φ₁ Φ₂ u₁ u₂ =
      symmBilayerEnergy A₁ A₂ lam mu Φ₁ Φ₂ ((1 / 2 : ℝ) • (u₁ - u₂)) +
        2 * intralayerEnergy (moireMatrix A₁ A₂) lam mu ((1 / 2 : ℝ) • (u₁ + u₂)) := by
  rw [bilayerTotalEnergy,
    intralayerEnergy_add_parallelogram (moireMatrix A₁ A₂) hbulk hshear hu₁ hu₂ hi₁ hi₂]
  have hv : (2 : ℝ) • ((1 / 2 : ℝ) • (u₁ - u₂)) = u₁ - u₂ := by ext x i; simp
  rw [symmBilayerEnergy, hv]; ring

/-- Symmetrizing $(\mathbf{u}_1, \mathbf{u}_2) \mapsto (\mathbf{u}, -\mathbf{u})$ with
$\mathbf{u} = \frac{1}{2}(\mathbf{u}_1 - \mathbf{u}_2)$ never increases total energy when
$\lambda + \mu \ge 0$ and $\mu \ge 0$. -/
theorem symmBilayerEnergy_le_bilayerTotalEnergy (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ)
    {lam mu : ℝ} (hbulk : 0 ≤ lam + mu) (hshear : 0 ≤ mu) (Φ₁ Φ₂ : (Fin 2 → ℝ) → ℝ)
    {u₁ u₂ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hu₁ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₁ x)
    (hu₂ : ∀ x ∈ unitCell (moireMatrix A₁ A₂), DifferentiableAt ℝ u₂ x)
    (hi₁ : IntegrableOn (intralayerDensity lam mu u₁) (unitCell (moireMatrix A₁ A₂)))
    (hi₂ : IntegrableOn (intralayerDensity lam mu u₂) (unitCell (moireMatrix A₁ A₂))) :
    symmBilayerEnergy A₁ A₂ lam mu Φ₁ Φ₂ ((1 / 2 : ℝ) • (u₁ - u₂)) ≤
      bilayerTotalEnergy A₁ A₂ lam mu lam mu Φ₁ Φ₂ u₁ u₂ := by
  rw [bilayerTotalEnergy_parallelogram_split A₁ A₂ hbulk hshear Φ₁ Φ₂ hu₁ hu₂ hi₁ hi₂]
  have h0 := intralayerEnergy_nonneg (moireMatrix A₁ A₂) hbulk hshear ((1 / 2 : ℝ) • (u₁ + u₂))
  linarith

end Papers.arxiv_2211_12274

end
