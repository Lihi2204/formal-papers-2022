module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Yuan Xu, "Positive definite
   functions on a regular domain", arXiv:2204.05696v3, https://arxiv.org/abs/2204.05696, DOI:
   https://doi.org/10.1093/imanum/drae074. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Positive Definite Functions and Reproducing Kernels on Regular Domains

Domain-level positive-definite functions, strictly positive-definite functions, and reproducing
kernels for orthogonal polynomial spaces following Buhmann and Xu, *Positive definite functions on
a regular domain* (`arXiv:2204.05696v3`, `main.tex`), under standard
Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2204.05696»`:

* `cosDistMatrix`, `distCosMatrix`, `IsPosDefOnDomain`, `IsStrictlyPosDefOnDomain`,
  `IsPosDefOnDistDomain`, `IsStrictlyPosDefOnDistDomain`: nodal matrices and $\Phi(\Omega)$,
  $\mathrm{S}\Phi(\Omega)$ predicates.
* `isPosDefOnDomain_iff_posSemidef`, `isStrictlyPosDefOnDomain_iff_isStrictlyPosDef`,
  `IsStrictlyPosDefOnDomain.isPosDefOnDomain`, `IsStrictlyPosDefOnDomain.isUnit_cosDistMatrix`,
  `IsStrictlyPosDefOnDomain.existsUnique_interpolation`,
  `IsPosDefOnDomain.of_tendstoUniformlyOn`: kernel equivalences, scattered-data interpolation, and
  uniform-limit closure.
* `IsPosDefOnDomain.finset_sum`, `IsPosDefOnDomain.mul`,
  `IsStrictlyPosDefOnDomain.finset_sum_of_exists_pos`,
  `IsStrictlyPosDefOnDomain.mul_isPosDefOnDomain`, `IsStrictlyPosDefOnDomain.mul`,
  `IsPosDefOnDomain.comp_map`, `IsStrictlyPosDefOnDomain.comp_injective`,
  `isPosDefOnDomain_congr_equiv`, `isStrictlyPosDefOnDomain_congr_equiv`: cone closure, Schur
  Hadamard products, and distance-preserving transfers.
* `IsReproducingKernelOn`, `IsWeightedReproducingKernelOn`,
  `isWeightedReproducingKernelOn_iff_withDensity`, `IsReproducingKernelOn.unique`,
  `orthoBasisKernel`, `orthoBasisProj`, `isReproducingKernelOn_orthoBasisKernel`,
  `orthoBasisProj_eq_integral`, `orthoBasisProj_eq_self`: reproducing kernels and finite
  orthonormal projections.
* `exists_mvPolynomial_half_add_sub`, `exists_even_pow_decomp`: reflection-averaging bivariate
  polynomial and even-polynomial reductions.

## Source correspondence

* `main.tex` (`arXiv:2204.05696v3`), Section 1 (Definition 1.1) and Section 4.1: `cosDistMatrix`,
  `distCosMatrix`, `IsPosDefOnDomain`, `IsStrictlyPosDefOnDomain`,
  `isPosDefOnDomain_iff_posSemidef`, `isStrictlyPosDefOnDomain_iff_isStrictlyPosDef`,
  `IsStrictlyPosDefOnDomain.existsUnique_interpolation`.
* `main.tex` (`arXiv:2204.05696v3`), Section 2.2, Definition 2.3 and Eq. (2.8):
  `IsReproducingKernelOn`, `IsWeightedReproducingKernelOn`, `IsReproducingKernelOn.unique`,
  `orthoBasisKernel`, `orthoBasisProj`, `isReproducingKernelOn_orthoBasisKernel`.
* `main.tex` (`arXiv:2204.05696v3`), Section 2.3 and Section 1: cone operations, Schur product
  closure, and isometric embedding transfer.
* `main.tex` (`arXiv:2204.05696v3`), Section 4, Eqs. (4.2), (4.4), (4.6), and (4.8):
  `exists_mvPolynomial_half_add_sub`, `exists_even_pow_decomp`.
-/

public section

open Filter MeasureTheory
open scoped Topology MatrixOrder ENNReal Polynomial

namespace Papers.arxiv_2204_05696

/-! ### Domain nodal matrices, $\Phi(\Omega)$, and $\mathrm{S}\Phi(\Omega)$ -/

section DomainKernels
open Matrix
section NodalMatrix
variable {Ω : Type*}

/-- The $N \times N$ cosine-distance nodal matrix $(f(\mathrm{cosDist}(x_i, x_j)))_{i,j}$ associated
with `cosDist : Ω → Ω → ℝ`, `f : ℝ → ℝ`, and `x : Fin N → Ω`. -/
def cosDistMatrix (cosDist : Ω → Ω → ℝ) (f : ℝ → ℝ) {N : ℕ} (x : Fin N → Ω) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ f (cosDist (x i) (x j))
theorem cosDistMatrix_def (cosDist : Ω → Ω → ℝ) (f : ℝ → ℝ) {N : ℕ} (x : Fin N → Ω) :
    cosDistMatrix cosDist f x = Matrix.of fun i j ↦ f (cosDist (x i) (x j)) := by rfl
@[simp, grind =] theorem cosDistMatrix_apply (cosDist : Ω → Ω → ℝ) (f : ℝ → ℝ) {N : ℕ}
    (x : Fin N → Ω) (i j : Fin N) : cosDistMatrix cosDist f x i j = f (cosDist (x i) (x j)) := by
  rfl

/-- The $N \times N$ geodesic-distance nodal matrix $(f(\cos(d(x_i, x_j))))_{i,j}$ associated with a
distance `d : Ω → Ω → ℝ`, `f : ℝ → ℝ`, and `x : Fin N → Ω`. -/
noncomputable def distCosMatrix (d : Ω → Ω → ℝ) (f : ℝ → ℝ) {N : ℕ} (x : Fin N → Ω) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ f (Real.cos (d (x i) (x j)))
theorem distCosMatrix_def (d : Ω → Ω → ℝ) (f : ℝ → ℝ) {N : ℕ} (x : Fin N → Ω) :
    distCosMatrix d f x = Matrix.of fun i j ↦ f (Real.cos (d (x i) (x j))) := by rfl
@[simp, grind =] theorem distCosMatrix_apply (d : Ω → Ω → ℝ) (f : ℝ → ℝ) {N : ℕ} (x : Fin N → Ω)
    (i j : Fin N) : distCosMatrix d f x i j = f (Real.cos (d (x i) (x j))) := by rfl
theorem distCosMatrix_eq_cosDistMatrix_cos (d : Ω → Ω → ℝ) (f : ℝ → ℝ) {N : ℕ} (x : Fin N → Ω) :
    distCosMatrix d f x = cosDistMatrix (fun a b ↦ Real.cos (d a b)) f x := by rfl

private lemma cos_dist_eq_of_eq_arccos {cosDist d : Ω → Ω → ℝ} {a b : Ω}
    (hIcc : cosDist a b ∈ Set.Icc (-1 : ℝ) 1) (hd : d a b = Real.arccos (cosDist a b)) :
    Real.cos (d a b) = cosDist a b := by
  rw [hd]; exact Real.cos_arccos hIcc.1 hIcc.2

/-- When `cosDist` maps into `[-1, 1]` and `d = arccos ∘ cosDist`, `distCosMatrix d f x` agrees
with `cosDistMatrix cosDist f x`. -/
theorem distCosMatrix_eq_cosDistMatrix_of_eq_arccos {cosDist d : Ω → Ω → ℝ}
    (hIcc : ∀ a b : Ω, cosDist a b ∈ Set.Icc (-1 : ℝ) 1)
    (hd : ∀ a b : Ω, d a b = Real.arccos (cosDist a b)) (f : ℝ → ℝ) {N : ℕ} (x : Fin N → Ω) :
    distCosMatrix d f x = cosDistMatrix cosDist f x := by
  ext i j; simp [cos_dist_eq_of_eq_arccos (hIcc (x i) (x j)) (hd (x i) (x j))]

/-- Combined `arccos` guard bridge: if `cosDist` maps into `[-1, 1]` and `d = arccos ∘ cosDist`,
then `d` maps into `[0, π]`, `cos ∘ d = cosDist`, and `distCosMatrix` equals `cosDistMatrix`. -/
theorem dist_mem_Icc_and_cos_eq_and_distCosMatrix_eq {cosDist d : Ω → Ω → ℝ}
    (hIcc : ∀ a b : Ω, cosDist a b ∈ Set.Icc (-1 : ℝ) 1)
    (hd : ∀ a b : Ω, d a b = Real.arccos (cosDist a b)) :
    (∀ a b : Ω, d a b ∈ Set.Icc 0 Real.pi) ∧
      (∀ a b : Ω, Real.cos (d a b) = cosDist a b) ∧
      ∀ (f : ℝ → ℝ) {N : ℕ} (x : Fin N → Ω),
        distCosMatrix d f x = cosDistMatrix cosDist f x :=
  ⟨fun a b ↦ by rw [hd a b]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,
    fun a b ↦ cos_dist_eq_of_eq_arccos (hIcc a b) (hd a b),
    fun f _ x ↦ distCosMatrix_eq_cosDistMatrix_of_eq_arccos hIcc hd f x⟩
end NodalMatrix

section DomainDefs
variable {Ω : Type*}

/-- A real function `f : ℝ → ℝ` is a **positive definite function on a domain** (`f ∈ Φ(Ω)`) with
respect to `cosDist : Ω → Ω → ℝ` if `f` is continuous on `[-1, 1]` and every distinct-point nodal
matrix `cosDistMatrix cosDist f x` is positive semidefinite. -/
def IsPosDefOnDomain (cosDist : Ω → Ω → ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
    ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x → (cosDistMatrix cosDist f x).PosSemidef
theorem isPosDefOnDomain_def (cosDist : Ω → Ω → ℝ) (f : ℝ → ℝ) :
    IsPosDefOnDomain cosDist f ↔ ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
      ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x →
        (cosDistMatrix cosDist f x).PosSemidef := by rfl
@[grind =] theorem isPosDefOnDomain_iff {cosDist : Ω → Ω → ℝ} {f : ℝ → ℝ} :
    IsPosDefOnDomain cosDist f ↔ ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
      ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x →
        (cosDistMatrix cosDist f x).PosSemidef := by rfl

/-- A real function `f : ℝ → ℝ` is a **strictly positive definite function on a domain**
(`f ∈ SΦ(Ω)`) with respect to `cosDist : Ω → Ω → ℝ` if `f` is continuous on `[-1, 1]` and every
distinct-point nodal matrix `cosDistMatrix cosDist f x` is positive definite. -/
def IsStrictlyPosDefOnDomain (cosDist : Ω → Ω → ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
    ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x → (cosDistMatrix cosDist f x).PosDef
theorem isStrictlyPosDefOnDomain_def (cosDist : Ω → Ω → ℝ) (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDomain cosDist f ↔ ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
      ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x → (cosDistMatrix cosDist f x).PosDef := by rfl
@[grind =] theorem isStrictlyPosDefOnDomain_iff {cosDist : Ω → Ω → ℝ} {f : ℝ → ℝ} :
    IsStrictlyPosDefOnDomain cosDist f ↔ ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
      ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x → (cosDistMatrix cosDist f x).PosDef := by rfl

/-- Positive definiteness on a domain equipped with a geodesic distance `d : Ω → Ω → ℝ`. -/
def IsPosDefOnDistDomain (d : Ω → Ω → ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
    ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x → (distCosMatrix d f x).PosSemidef
theorem isPosDefOnDistDomain_def (d : Ω → Ω → ℝ) (f : ℝ → ℝ) :
    IsPosDefOnDistDomain d f ↔ ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
      ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x → (distCosMatrix d f x).PosSemidef := by rfl
theorem isPosDefOnDistDomain_iff_isPosDefOnDomain_cos (d : Ω → Ω → ℝ) (f : ℝ → ℝ) :
    IsPosDefOnDistDomain d f ↔ IsPosDefOnDomain (fun a b ↦ Real.cos (d a b)) f := by
  simp only [isPosDefOnDistDomain_def, isPosDefOnDomain_def, distCosMatrix_eq_cosDistMatrix_cos]

/-- Strict positive definiteness on a domain equipped with a geodesic distance `d : Ω → Ω → ℝ`. -/
def IsStrictlyPosDefOnDistDomain (d : Ω → Ω → ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
    ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x → (distCosMatrix d f x).PosDef
theorem isStrictlyPosDefOnDistDomain_def (d : Ω → Ω → ℝ) (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDistDomain d f ↔ ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
      ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x → (distCosMatrix d f x).PosDef := by rfl
theorem isStrictlyPosDefOnDistDomain_iff_isStrictlyPosDefOnDomain_cos (d : Ω → Ω → ℝ) (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDistDomain d f ↔ IsStrictlyPosDefOnDomain (fun a b ↦ Real.cos (d a b)) f := by
  simp only [isStrictlyPosDefOnDistDomain_def, isStrictlyPosDefOnDomain_def,
    distCosMatrix_eq_cosDistMatrix_cos]

@[simp] theorem isPosDefOnDistDomain_arccos_iff {cosDist : Ω → Ω → ℝ}
    (hIcc : ∀ a b : Ω, cosDist a b ∈ Set.Icc (-1 : ℝ) 1) (f : ℝ → ℝ) :
    IsPosDefOnDistDomain (fun a b ↦ Real.arccos (cosDist a b)) f ↔ IsPosDefOnDomain cosDist f := by
  simp only [isPosDefOnDistDomain_def, isPosDefOnDomain_def,
    distCosMatrix_eq_cosDistMatrix_of_eq_arccos hIcc (fun _ _ ↦ rfl)]

@[simp] theorem isStrictlyPosDefOnDistDomain_arccos_iff {cosDist : Ω → Ω → ℝ}
    (hIcc : ∀ a b : Ω, cosDist a b ∈ Set.Icc (-1 : ℝ) 1) (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDistDomain (fun a b ↦ Real.arccos (cosDist a b)) f ↔
      IsStrictlyPosDefOnDomain cosDist f := by
  simp only [isStrictlyPosDefOnDistDomain_def, isStrictlyPosDefOnDomain_def,
    distCosMatrix_eq_cosDistMatrix_of_eq_arccos hIcc (fun _ _ ↦ rfl)]

/-- When `cosDist` maps into `[-1, 1]` and `d = arccos ∘ cosDist`, `IsPosDefOnDistDomain d` agrees
with `IsPosDefOnDomain cosDist`. -/
theorem isPosDefOnDistDomain_iff_of_eq_arccos {cosDist d : Ω → Ω → ℝ}
    (hIcc : ∀ a b : Ω, cosDist a b ∈ Set.Icc (-1 : ℝ) 1)
    (hd : ∀ a b : Ω, d a b = Real.arccos (cosDist a b)) (f : ℝ → ℝ) :
    IsPosDefOnDistDomain d f ↔ IsPosDefOnDomain cosDist f := by
  simp only [isPosDefOnDistDomain_def, isPosDefOnDomain_def,
    distCosMatrix_eq_cosDistMatrix_of_eq_arccos hIcc hd]

/-- When `cosDist` maps into `[-1, 1]` and `d = arccos ∘ cosDist`, `IsStrictlyPosDefOnDistDomain d`
agrees with `IsStrictlyPosDefOnDomain cosDist`. -/
theorem isStrictlyPosDefOnDistDomain_iff_of_eq_arccos {cosDist d : Ω → Ω → ℝ}
    (hIcc : ∀ a b : Ω, cosDist a b ∈ Set.Icc (-1 : ℝ) 1)
    (hd : ∀ a b : Ω, d a b = Real.arccos (cosDist a b)) (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDistDomain d f ↔ IsStrictlyPosDefOnDomain cosDist f := by
  simp only [isStrictlyPosDefOnDistDomain_def, isStrictlyPosDefOnDomain_def,
    distCosMatrix_eq_cosDistMatrix_of_eq_arccos hIcc hd]
end DomainDefs

/-! ### Distinct-vs-repeated kernel equivalences, interpolation, and uniform limits -/

section KernelEquivalences
variable {Ω : Type*} {cosDist : Ω → Ω → ℝ} {f : ℝ → ℝ}

private lemma pair_injective_of_ne {a b : Ω} (hab : a ≠ b) : Function.Injective ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij hab | exact absurd hij.symm hab

private lemma isHermitian_of_distinct_posSemidef
    (h : ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x → (cosDistMatrix cosDist f x).PosSemidef) :
    (Matrix.of fun a b : Ω ↦ f (cosDist a b)).IsHermitian := by
  ext a b; simp only [conjTranspose_apply, of_apply, star_trivial]
  by_cases hab : a = b
  · rw [hab]
  · simpa [cosDistMatrix_apply] using (h 2 ![a, b] (pair_injective_of_ne hab)).isHermitian.apply 0 1

/-- **Distinct-vs-repeated equivalence for $\Phi(\Omega)$.** A profile `f` belongs to
`IsPosDefOnDomain cosDist` if and only if `f` is continuous on `[-1, 1]` and the domain kernel
`(x, y) ↦ f (cosDist x y)` is `Matrix.PosSemidef` on arbitrary (possibly repeated) point tuples. -/
theorem isPosDefOnDomain_iff_posSemidef (cosDist : Ω → Ω → ℝ) (f : ℝ → ℝ) :
    IsPosDefOnDomain cosDist f ↔
      ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧ Matrix.PosSemidef (fun x y : Ω ↦ f (cosDist x y)) := by
  rw [isPosDefOnDomain_def]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun hpsd N x _ ↦ hpsd.submatrix x⟩
  refine TauCeti.posSemidef_of_support_posSemidef (fun x y : Ω ↦ f (cosDist x y))
    (isHermitian_of_distinct_posSemidef h) fun w ↦ ?_
  let e : Fin (Fintype.card w.support) ≃ w.support := (Fintype.equivFin w.support).symm
  have hinj : Function.Injective (fun i ↦ (e i : Ω)) := Subtype.coe_injective.comp e.injective
  convert (h (Fintype.card w.support) (fun i ↦ (e i : Ω)) hinj).submatrix e.symm using 1
  ext i j; simp [cosDistMatrix_apply]

/-- **Kernel equivalence for $\mathrm{S}\Phi(\Omega)$.** A profile `f` belongs to
`IsStrictlyPosDefOnDomain cosDist` if and only if `f` is continuous on `[-1, 1]` and the domain
kernel `(x, y) ↦ f (cosDist x y)` satisfies `Matrix.IsStrictlyPosDef`. -/
theorem isStrictlyPosDefOnDomain_iff_isStrictlyPosDef (cosDist : Ω → Ω → ℝ) (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDomain cosDist f ↔
      ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
        Matrix.IsStrictlyPosDef (fun x y : Ω ↦ f (cosDist x y)) := by
  rw [isStrictlyPosDefOnDomain_def, Matrix.isStrictlyPosDef_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.2⟩
  exact ⟨isHermitian_of_distinct_posSemidef fun N x hx ↦ (h N x hx).posSemidef, h⟩

/-- Quadratic-form characterization of `IsPosDefOnDomain` for a symmetric cosine-distance kernel. -/
theorem isPosDefOnDomain_iff_sum_nonneg (hsymm : ∀ x y : Ω, cosDist x y = cosDist y x) :
    IsPosDefOnDomain cosDist f ↔ ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
      ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x → ∀ c : Fin N → ℝ,
        0 ≤ ∑ i, ∑ j, c i * f (cosDist (x i) (x j)) * c j := by
  rw [isPosDefOnDomain_def]
  refine and_congr_right fun _ ↦ forall_congr' fun N ↦ forall_congr' fun x ↦
    imp_congr_right fun _ ↦ ?_
  rw [posSemidef_iff_dotProduct_mulVec]
  have hH : (cosDistMatrix cosDist f x).IsHermitian := by
    ext i j; simp [cosDistMatrix_apply, hsymm (x j) (x i)]
  refine ⟨fun ⟨_, hnn⟩ c ↦ (hnn c).trans_eq ?_, fun hnn ↦ ⟨hH, fun c ↦ (hnn c).trans_eq ?_⟩⟩ <;>
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- Quadratic-form characterization of `IsStrictlyPosDefOnDomain` for a symmetric cosine-distance
kernel. -/
theorem isStrictlyPosDefOnDomain_iff_sum_pos (hsymm : ∀ x y : Ω, cosDist x y = cosDist y x) :
    IsStrictlyPosDefOnDomain cosDist f ↔ ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
      ∀ (N : ℕ) (x : Fin N → Ω), Function.Injective x → ∀ c : Fin N → ℝ, c ≠ 0 →
        0 < ∑ i, ∑ j, c i * f (cosDist (x i) (x j)) * c j := by
  rw [isStrictlyPosDefOnDomain_iff_isStrictlyPosDef, Matrix.isStrictlyPosDef_iff_sum_pos]
  refine and_congr_right fun _ ↦ ?_
  have hcsymm : ∀ x y : Ω, starRingEnd ℝ (f (cosDist x y)) = f (cosDist y x) := fun x y ↦ by
    simp [hsymm x y]
  simpa using and_iff_right hcsymm

/-- Positive semidefiniteness of the induced kernel on `Ω` (allowing repeated points). -/
theorem IsPosDefOnDomain.posSemidef (hf : IsPosDefOnDomain cosDist f) :
    Matrix.PosSemidef (fun x y : Ω ↦ f (cosDist x y)) :=
  ((isPosDefOnDomain_iff_posSemidef cosDist f).mp hf).2

/-- **Uniform-limit closure of $\Phi(\Omega)$.** If `cosDist` takes values in `[-1, 1]`, `F` is
eventually in `IsPosDefOnDomain cosDist` along a nontrivial filter `l`, and `F` converges uniformly
to `f` on `[-1, 1]`, then `f` belongs to `IsPosDefOnDomain cosDist`. -/
theorem IsPosDefOnDomain.of_tendstoUniformlyOn {ι : Type*} {l : Filter ι} [NeBot l]
    (hIcc : ∀ x y : Ω, cosDist x y ∈ Set.Icc (-1 : ℝ) 1) {F : ι → ℝ → ℝ}
    (hF : ∀ᶠ i in l, IsPosDefOnDomain cosDist (F i))
    (hunif : TendstoUniformlyOn F f l (Set.Icc (-1 : ℝ) 1)) :
    IsPosDefOnDomain cosDist f := by
  rw [isPosDefOnDomain_iff_posSemidef]
  refine ⟨hunif.continuousOn (hF.mono fun _ hi ↦ hi.1).frequently, ?_⟩
  exact Matrix.PosSemidef.of_tendsto (hF.mono fun _ hi ↦ hi.posSemidef)
    fun x y ↦ hunif.tendsto_at (hIcc x y)

namespace IsStrictlyPosDefOnDomain
/-- Strict positive definiteness of the induced kernel `(x, y) ↦ f (cosDist x y)` on `Ω`. -/
theorem isStrictlyPosDef (hf : IsStrictlyPosDefOnDomain cosDist f) :
    Matrix.IsStrictlyPosDef (fun x y : Ω ↦ f (cosDist x y)) :=
  ((isStrictlyPosDefOnDomain_iff_isStrictlyPosDef cosDist f).mp hf).2

/-- **Inclusion $\mathrm{S}\Phi(\Omega) \subseteq \Phi(\Omega)$.** -/
theorem isPosDefOnDomain (hf : IsStrictlyPosDefOnDomain cosDist f) :
    IsPosDefOnDomain cosDist f := ⟨hf.1, fun N x hx ↦ (hf.2 N x hx).posSemidef⟩

/-- Every strictly positive-definite function on `Ω` is strictly positive along `cosDist x x`. -/
theorem diag_pos (hf : IsStrictlyPosDefOnDomain cosDist f) (x : Ω) : 0 < f (cosDist x x) :=
  hf.isStrictlyPosDef.diag_pos x

/-- Every distinct-point nodal matrix of `f ∈ SΦ(Ω)` is invertible (`IsUnit`). -/
theorem isUnit_cosDistMatrix (hf : IsStrictlyPosDefOnDomain cosDist f) {N : ℕ} {x : Fin N → Ω}
    (hx : Function.Injective x) : IsUnit (cosDistMatrix cosDist f x) := (hf.2 N x hx).isUnit

/-- Every distinct-point nodal matrix of `f ∈ SΦ(Ω)` has strictly positive determinant. -/
theorem det_cosDistMatrix_pos (hf : IsStrictlyPosDefOnDomain cosDist f) {N : ℕ} {x : Fin N → Ω}
    (hx : Function.Injective x) : 0 < (cosDistMatrix cosDist f x).det :=
  hf.isStrictlyPosDef.det_submatrix_pos hx

/-- **Unique scattered-data interpolation solvability.** For any `f ∈ SΦ(Ω)`, distinct nodes
`x : Fin N → Ω`, and data `b : Fin N → ℝ`, there exists a unique `lam : Fin N → ℝ` satisfying
`∑ j, lam j * f (cosDist (x i) (x j)) = b i` for all `i : Fin N`. -/
theorem existsUnique_interpolation (hf : IsStrictlyPosDefOnDomain cosDist f) {N : ℕ}
    {x : Fin N → Ω} (hx : Function.Injective x) (b : Fin N → ℝ) :
    ∃! lam : Fin N → ℝ, ∀ i : Fin N, ∑ j : Fin N, lam j * f (cosDist (x i) (x j)) = b i := by
  let A : Matrix (Fin N) (Fin N) ℝ := cosDistMatrix cosDist f x
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp (hf.isUnit_cosDistMatrix hx)
  have heq (lam : Fin N → ℝ) :
      (∀ i : Fin N, ∑ j : Fin N, lam j * f (cosDist (x i) (x j)) = b i) ↔ A *ᵥ lam = b := by
    refine (forall_congr' fun i ↦ ?_).trans funext_iff.symm
    simp only [A, mulVec, dotProduct, cosDistMatrix_apply, mul_comm]
  simp_rw [heq]
  refine ⟨A⁻¹ *ᵥ b, ?_, fun lam hlam ↦ ?_⟩
  · dsimp only; rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
  · dsimp only at hlam ⊢; rw [← hlam, mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec]
end IsStrictlyPosDefOnDomain
end KernelEquivalences

/-! ### Convex-cone operations, Schur Hadamard closure, and isometric transfer -/

section ConeAndSchur
variable {Ω : Type*} {cosDist : Ω → Ω → ℝ}
namespace IsPosDefOnDomain
/-- The zero function belongs to $\Phi(\Omega)$. -/
theorem zero : IsPosDefOnDomain cosDist 0 := (isPosDefOnDomain_iff_posSemidef cosDist 0).mpr
  ⟨continuousOn_const, TauCeti.posSemidef_const_of_nonneg le_rfl⟩

/-- Every nonnegative constant function `t ↦ c` belongs to $\Phi(\Omega)$. -/
theorem const_of_nonneg {c : ℝ} (hc : 0 ≤ c) : IsPosDefOnDomain cosDist (fun _ ↦ c) :=
  (isPosDefOnDomain_iff_posSemidef cosDist _).mpr
    ⟨continuousOn_const, TauCeti.posSemidef_const_of_nonneg hc⟩

/-- The constant function `t ↦ 1` belongs to $\Phi(\Omega)$. -/
theorem one : IsPosDefOnDomain cosDist (fun _ ↦ (1 : ℝ)) := const_of_nonneg zero_le_one

/-- Pointwise sum of two functions in $\Phi(\Omega)$ belongs to $\Phi(\Omega)$. -/
theorem add {f g : ℝ → ℝ} (hf : IsPosDefOnDomain cosDist f) (hg : IsPosDefOnDomain cosDist g) :
    IsPosDefOnDomain cosDist (fun t ↦ f t + g t) :=
  (isPosDefOnDomain_iff_posSemidef cosDist _).mpr ⟨hf.1.add hg.1, hf.posSemidef.add hg.posSemidef⟩

/-- Nonnegative scalar multiple `c • f` of `f ∈ Φ(Ω)` belongs to $\Phi(\Omega)$. -/
theorem smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ} (hf : IsPosDefOnDomain cosDist f) :
    IsPosDefOnDomain cosDist (c • f) :=
  (isPosDefOnDomain_iff_posSemidef cosDist _).mpr
    ⟨continuousOn_const.smul hf.1, hf.posSemidef.smul hc⟩

/-- Finite nonnegative linear combinations in $\Phi(\Omega)$ remain in $\Phi(\Omega)$. -/
theorem finset_sum {ι : Type*} (s : Finset ι) {c : ι → ℝ} {f : ι → ℝ → ℝ}
    (hc : ∀ j ∈ s, 0 ≤ c j) (hf : ∀ j ∈ s, IsPosDefOnDomain cosDist (f j)) :
    IsPosDefOnDomain cosDist (∑ j ∈ s, c j • f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hf a (Finset.mem_insert_self a s)).smul_of_nonneg
      (hc a (Finset.mem_insert_self a s))).add
      (ih (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- **Schur's product theorem for $\Phi(\Omega)$.** -/
theorem mul {f g : ℝ → ℝ} (hf : IsPosDefOnDomain cosDist f) (hg : IsPosDefOnDomain cosDist g) :
    IsPosDefOnDomain cosDist (fun t ↦ f t * g t) :=
  (isPosDefOnDomain_iff_posSemidef cosDist _).mpr
    ⟨hf.1.mul hg.1, hf.posSemidef.hadamard hg.posSemidef⟩
end IsPosDefOnDomain

@[simp] theorem isPosDefOnDomain_zero : IsPosDefOnDomain cosDist 0 := IsPosDefOnDomain.zero

namespace IsStrictlyPosDefOnDomain
/-- Adding a function in $\Phi(\Omega)$ to `f ∈ SΦ(Ω)` preserves $\mathrm{S}\Phi(\Omega)$. -/
theorem add_isPosDefOnDomain {f g : ℝ → ℝ} (hf : IsStrictlyPosDefOnDomain cosDist f)
    (hg : IsPosDefOnDomain cosDist g) : IsStrictlyPosDefOnDomain cosDist (fun t ↦ f t + g t) :=
  (isStrictlyPosDefOnDomain_iff_isStrictlyPosDef cosDist _).mpr
    ⟨hf.1.add hg.1, hf.isStrictlyPosDef.add_posSemidef hg.posSemidef⟩

/-- Pointwise sum of two functions in $\mathrm{S}\Phi(\Omega)$ belongs to $\mathrm{S}\Phi(\Omega)$.
-/
theorem add {f g : ℝ → ℝ} (hf : IsStrictlyPosDefOnDomain cosDist f)
    (hg : IsStrictlyPosDefOnDomain cosDist g) :
    IsStrictlyPosDefOnDomain cosDist (fun t ↦ f t + g t) :=
  hf.add_isPosDefOnDomain hg.isPosDefOnDomain

/-- Scaling by a strictly positive real constant preserves $\mathrm{S}\Phi(\Omega)$. -/
theorem smul_of_pos {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} (hf : IsStrictlyPosDefOnDomain cosDist f) :
    IsStrictlyPosDefOnDomain cosDist (c • f) :=
  (isStrictlyPosDefOnDomain_iff_isStrictlyPosDef cosDist _).mpr
    ⟨continuousOn_const.smul hf.1, hf.isStrictlyPosDef.smul_of_pos hc⟩

/-- A finite nonnegative linear combination in $\Phi(\Omega)$ lies in $\mathrm{S}\Phi(\Omega)$ when
some summand has strictly positive coefficient and lies in $\mathrm{S}\Phi(\Omega)$. -/
theorem finset_sum_of_isPosDefOnDomain_of_exists_pos {ι : Type*} (s : Finset ι) {c : ι → ℝ}
    {f : ι → ℝ → ℝ} (hc : ∀ j ∈ s, 0 ≤ c j) (hf : ∀ j ∈ s, IsPosDefOnDomain cosDist (f j))
    (hpos : ∃ j₀ ∈ s, 0 < c j₀ ∧ IsStrictlyPosDefOnDomain cosDist (f j₀)) :
    IsStrictlyPosDefOnDomain cosDist (∑ j ∈ s, c j • f j) := by
  classical
  obtain ⟨j₀, hj₀, hcj₀, hfj₀⟩ := hpos
  rw [← Finset.add_sum_erase s (fun j ↦ c j • f j) hj₀]
  exact (hfj₀.smul_of_pos hcj₀).add_isPosDefOnDomain
    (IsPosDefOnDomain.finset_sum (s.erase j₀)
      (fun j hj ↦ hc j (Finset.mem_of_mem_erase hj))
      (fun j hj ↦ hf j (Finset.mem_of_mem_erase hj)))

/-- Any finite nonnegative linear combination in $\mathrm{S}\Phi(\Omega)$ with at least one
strictly positive coefficient belongs to $\mathrm{S}\Phi(\Omega)$. -/
theorem finset_sum_of_exists_pos {ι : Type*} (s : Finset ι) {c : ι → ℝ} {f : ι → ℝ → ℝ}
    (hc : ∀ j ∈ s, 0 ≤ c j) (hf : ∀ j ∈ s, IsStrictlyPosDefOnDomain cosDist (f j))
    (hpos : ∃ j₀ ∈ s, 0 < c j₀) :
    IsStrictlyPosDefOnDomain cosDist (∑ j ∈ s, c j • f j) := by
  obtain ⟨j₀, hj₀, hcj₀⟩ := hpos
  exact finset_sum_of_isPosDefOnDomain_of_exists_pos s hc
    (fun j hj ↦ (hf j hj).isPosDefOnDomain) ⟨j₀, hj₀, hcj₀, hf j₀ hj₀⟩

/-- **Schur--Oppenheim product theorem for $\mathrm{S}\Phi(\Omega)$.** -/
theorem mul_isPosDefOnDomain {f g : ℝ → ℝ} (hf : IsStrictlyPosDefOnDomain cosDist f)
    (hg : IsPosDefOnDomain cosDist g) (hdiag : ∀ x : Ω, 0 < g (cosDist x x)) :
    IsStrictlyPosDefOnDomain cosDist (fun t ↦ f t * g t) :=
  (isStrictlyPosDefOnDomain_iff_isStrictlyPosDef cosDist _).mpr
    ⟨hf.1.mul hg.1, hf.isStrictlyPosDef.hadamard_posSemidef hg.posSemidef hdiag⟩

/-- **Schur's product theorem for $\mathrm{S}\Phi(\Omega)$.** -/
theorem mul {f g : ℝ → ℝ} (hf : IsStrictlyPosDefOnDomain cosDist f)
    (hg : IsStrictlyPosDefOnDomain cosDist g) :
    IsStrictlyPosDefOnDomain cosDist (fun t ↦ f t * g t) :=
  hf.mul_isPosDefOnDomain hg.isPosDefOnDomain hg.diag_pos
end IsStrictlyPosDefOnDomain
end ConeAndSchur

section IsometricTransfer
variable {Ω₁ Ω₂ : Type*} {cosDist₁ : Ω₁ → Ω₁ → ℝ} {cosDist₂ : Ω₂ → Ω₂ → ℝ} {f : ℝ → ℝ}

/-- Pulling back along a cosine-distance-preserving map `ι : Ω₁ → Ω₂` transfers $\Phi(\Omega_2)$
into $\Phi(\Omega_1)$. -/
theorem IsPosDefOnDomain.comp_map (hf : IsPosDefOnDomain cosDist₂ f) (ι : Ω₁ → Ω₂)
    (hι : ∀ x y : Ω₁, cosDist₂ (ι x) (ι y) = cosDist₁ x y) :
    IsPosDefOnDomain cosDist₁ f := by
  rw [isPosDefOnDomain_iff_posSemidef]
  have hsub : Matrix.PosSemidef (fun x y : Ω₁ ↦ f (cosDist₂ (ι x) (ι y))) :=
    hf.posSemidef.submatrix ι
  exact ⟨hf.1, by simpa only [hι] using hsub⟩

/-- Pulling back along an injective cosine-distance-preserving map `ι : Ω₁ → Ω₂` transfers
$\mathrm{S}\Phi(\Omega_2)$ into $\mathrm{S}\Phi(\Omega_1)$. -/
theorem IsStrictlyPosDefOnDomain.comp_injective (hf : IsStrictlyPosDefOnDomain cosDist₂ f)
    {ι : Ω₁ → Ω₂} (hinj : Function.Injective ι)
    (hι : ∀ x y : Ω₁, cosDist₂ (ι x) (ι y) = cosDist₁ x y) :
    IsStrictlyPosDefOnDomain cosDist₁ f := by
  refine ⟨hf.1, fun N x hx ↦ ?_⟩
  have heq : cosDistMatrix cosDist₁ f x = cosDistMatrix cosDist₂ f (ι ∘ x) := by
    ext i j; simp [cosDistMatrix_apply, hι]
  exact heq ▸ hf.2 N (ι ∘ x) (hinj.comp hx)

/-- A cosine-distance-preserving bijection `e : Ω₁ ≃ Ω₂` identifies $\Phi(\Omega_1)$ and
$\Phi(\Omega_2)$. -/
theorem isPosDefOnDomain_congr_equiv (e : Ω₁ ≃ Ω₂)
    (he : ∀ x y : Ω₁, cosDist₂ (e x) (e y) = cosDist₁ x y) (f : ℝ → ℝ) :
    IsPosDefOnDomain cosDist₁ f ↔ IsPosDefOnDomain cosDist₂ f :=
  ⟨fun hf ↦ hf.comp_map e.symm fun u v ↦ by simpa using (he (e.symm u) (e.symm v)).symm,
    fun hf ↦ hf.comp_map e he⟩

/-- A cosine-distance-preserving bijection `e : Ω₁ ≃ Ω₂` identifies $\mathrm{S}\Phi(\Omega_1)$ and
$\mathrm{S}\Phi(\Omega_2)$. -/
theorem isStrictlyPosDefOnDomain_congr_equiv (e : Ω₁ ≃ Ω₂)
    (he : ∀ x y : Ω₁, cosDist₂ (e x) (e y) = cosDist₁ x y) (f : ℝ → ℝ) :
    IsStrictlyPosDefOnDomain cosDist₁ f ↔ IsStrictlyPosDefOnDomain cosDist₂ f :=
  ⟨fun hf ↦ hf.comp_injective e.symm.injective fun u v ↦ by
      simpa using (he (e.symm u) (e.symm v)).symm,
    fun hf ↦ hf.comp_injective e.injective he⟩
end IsometricTransfer
end DomainKernels

/-! ### Reproducing kernels for orthogonal function spaces -/

section ReproducingKernel
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real kernel `K : Ω → Ω → ℝ` is a **reproducing kernel** of `V : Submodule ℝ (Ω → ℝ)` with
respect to `μ : Measure Ω` if `K` is symmetric, every slice `x ↦ K x y` lies in `V`, and
`∫ y, K x y * Q y ∂μ = Q x` with `μ`-integrable integrand for all `Q ∈ V` and `x : Ω`. -/
def IsReproducingKernelOn (V : Submodule ℝ (Ω → ℝ)) (μ : Measure Ω) (K : Ω → Ω → ℝ) : Prop :=
  (∀ x y : Ω, K x y = K y x) ∧ (∀ y : Ω, (fun x ↦ K x y) ∈ V) ∧
    (∀ Q ∈ V, ∀ x : Ω, Integrable (fun y ↦ K x y * Q y) μ) ∧
    ∀ Q ∈ V, ∀ x : Ω, ∫ y, K x y * Q y ∂μ = Q x
theorem isReproducingKernelOn_def (V : Submodule ℝ (Ω → ℝ)) (μ : Measure Ω) (K : Ω → Ω → ℝ) :
    IsReproducingKernelOn V μ K ↔ (∀ x y : Ω, K x y = K y x) ∧ (∀ y : Ω, (fun x ↦ K x y) ∈ V) ∧
      (∀ Q ∈ V, ∀ x : Ω, Integrable (fun y ↦ K x y * Q y) μ) ∧
      ∀ Q ∈ V, ∀ x : Ω, ∫ y, K x y * Q y ∂μ = Q x := by rfl
@[grind =] theorem isReproducingKernelOn_iff {V : Submodule ℝ (Ω → ℝ)} {μ : Measure Ω}
    {K : Ω → Ω → ℝ} :
    IsReproducingKernelOn V μ K ↔ (∀ x y : Ω, K x y = K y x) ∧ (∀ y : Ω, (fun x ↦ K x y) ∈ V) ∧
      (∀ Q ∈ V, ∀ x : Ω, Integrable (fun y ↦ K x y * Q y) μ) ∧
      ∀ Q ∈ V, ∀ x : Ω, ∫ y, K x y * Q y ∂μ = Q x := by rfl

/-- Weighted reproducing kernel predicate for `V : Submodule ℝ (Ω → ℝ)` with respect to base
measure `μ : Measure Ω` and weight `w : Ω → ℝ`, integrating `K x y * Q y * w y` against `μ`. -/
def IsWeightedReproducingKernelOn (V : Submodule ℝ (Ω → ℝ)) (μ : Measure Ω) (w : Ω → ℝ)
    (K : Ω → Ω → ℝ) : Prop :=
  (∀ x y : Ω, K x y = K y x) ∧ (∀ y : Ω, (fun x ↦ K x y) ∈ V) ∧
    (∀ Q ∈ V, ∀ x : Ω, Integrable (fun y ↦ K x y * Q y * w y) μ) ∧
    ∀ Q ∈ V, ∀ x : Ω, ∫ y, K x y * Q y * w y ∂μ = Q x
theorem isWeightedReproducingKernelOn_def (V : Submodule ℝ (Ω → ℝ)) (μ : Measure Ω) (w : Ω → ℝ)
    (K : Ω → Ω → ℝ) :
    IsWeightedReproducingKernelOn V μ w K ↔ (∀ x y : Ω, K x y = K y x) ∧
      (∀ y : Ω, (fun x ↦ K x y) ∈ V) ∧
      (∀ Q ∈ V, ∀ x : Ω, Integrable (fun y ↦ K x y * Q y * w y) μ) ∧
      ∀ Q ∈ V, ∀ x : Ω, ∫ y, K x y * Q y * w y ∂μ = Q x := by rfl
@[grind =] theorem isWeightedReproducingKernelOn_iff {V : Submodule ℝ (Ω → ℝ)} {μ : Measure Ω}
    {w : Ω → ℝ} {K : Ω → Ω → ℝ} :
    IsWeightedReproducingKernelOn V μ w K ↔ (∀ x y : Ω, K x y = K y x) ∧
      (∀ y : Ω, (fun x ↦ K x y) ∈ V) ∧
      (∀ Q ∈ V, ∀ x : Ω, Integrable (fun y ↦ K x y * Q y * w y) μ) ∧
      ∀ Q ∈ V, ∀ x : Ω, ∫ y, K x y * Q y * w y ∂μ = Q x := by rfl

/-- When `w` is measurable and nonnegative, `IsWeightedReproducingKernelOn V μ w K` is equivalent
to `IsReproducingKernelOn V (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) K`. -/
theorem isWeightedReproducingKernelOn_iff_withDensity {V : Submodule ℝ (Ω → ℝ)} {μ : Measure Ω}
    {w : Ω → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ y : Ω, 0 ≤ w y) (K : Ω → Ω → ℝ) :
    IsWeightedReproducingKernelOn V μ w K ↔
      IsReproducingKernelOn V (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) K := by
  rw [isWeightedReproducingKernelOn_def, isReproducingKernelOn_def]
  have hρ_meas : AEMeasurable (fun y ↦ ENNReal.ofReal (w y)) μ :=
    hw_meas.ennreal_ofReal.aemeasurable
  have hρ_lt : ∀ᵐ y ∂μ, ENNReal.ofReal (w y) < ∞ := ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hint_iff (Q : Ω → ℝ) (x : Ω) :
      Integrable (fun y ↦ K x y * Q y * w y) μ ↔
        Integrable (fun y ↦ K x y * Q y) (μ.withDensity fun y ↦ ENNReal.ofReal (w y)) := by
    rw [integrable_withDensity_iff_integrable_smul₀' hρ_meas hρ_lt]
    exact integrable_congr (ae_of_all μ fun y ↦ by
      simp [ENNReal.toReal_ofReal (hw_nonneg y), smul_eq_mul, mul_comm])
  have hinteg_eq (Q : Ω → ℝ) (x : Ω) :
      ∫ y, K x y * Q y ∂μ.withDensity (fun y ↦ ENNReal.ofReal (w y)) =
        ∫ y, K x y * Q y * w y ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hρ_meas hρ_lt]
    exact integral_congr_ae (ae_of_all μ fun y ↦ by
      simp [ENNReal.toReal_ofReal (hw_nonneg y), smul_eq_mul, mul_comm])
  exact ⟨fun ⟨hi, hr⟩ ↦ ⟨fun Q hQ x ↦ (hint_iff Q x).mp (hi Q hQ x),
      fun Q hQ x ↦ (hinteg_eq Q x).trans (hr Q hQ x)⟩,
    fun ⟨hi, hr⟩ ↦ ⟨fun Q hQ x ↦ (hint_iff Q x).mpr (hi Q hQ x),
      fun Q hQ x ↦ (hinteg_eq Q x).symm.trans (hr Q hQ x)⟩⟩

namespace IsReproducingKernelOn
variable {V : Submodule ℝ (Ω → ℝ)} {μ : Measure Ω} {K K₁ K₂ : Ω → Ω → ℝ}

theorem symm (hK : IsReproducingKernelOn V μ K) (x y : Ω) : K x y = K y x := hK.1 x y
theorem slice_mem_right (hK : IsReproducingKernelOn V μ K) (y : Ω) : (fun x ↦ K x y) ∈ V := hK.2.1 y

theorem integrable_mul (hK : IsReproducingKernelOn V μ K) {Q : Ω → ℝ} (hQ : Q ∈ V) (x : Ω) :
    Integrable (fun y ↦ K x y * Q y) μ := hK.2.2.1 Q hQ x

theorem integral_mul (hK : IsReproducingKernelOn V μ K) {Q : Ω → ℝ} (hQ : Q ∈ V) (x : Ω) :
    ∫ y, K x y * Q y ∂μ = Q x := hK.2.2.2 Q hQ x

/-- **Uniqueness of the reproducing kernel.** Any two reproducing kernels `K₁` and `K₂` of `(V, μ)`
are equal. -/
theorem unique (h₁ : IsReproducingKernelOn V μ K₁) (h₂ : IsReproducingKernelOn V μ K₂) :
    K₁ = K₂ := by
  ext x y
  calc
    K₁ x y = K₁ y x := h₁.symm x y
    _ = ∫ z, K₂ y z * K₁ z x ∂μ := (h₂.integral_mul (h₁.slice_mem_right x) y).symm
    _ = ∫ z, K₁ x z * K₂ z y ∂μ :=
      integral_congr_ae (ae_of_all μ fun z ↦ by dsimp only; rw [h₁.symm x z, h₂.symm y z, mul_comm])
    _ = K₂ x y := h₁.integral_mul (h₂.slice_mem_right y) x

/-- Every reproducing kernel is positive semidefinite as a matrix on `Ω`. -/
theorem posSemidef (hK : IsReproducingKernelOn V μ K) : Matrix.PosSemidef K := by
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr
    ⟨fun a b ↦ by simpa using hK.symm a b, fun {ι} _ v c ↦ ?_⟩
  have hint_pair (i j : ι) :
      Integrable (fun z ↦ c i * c j * (K (v i) z * K z (v j))) μ :=
    (hK.integrable_mul (hK.slice_mem_right (v j)) (v i)).const_mul (c i * c j)
  have hsq_eq (z : Ω) : (∑ i : ι, c i * K (v i) z) ^ 2 =
      ∑ i : ι, ∑ j : ι, c i * c j * (K (v i) z * K z (v j)) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hK.symm (v j) z]; ring
  have h0 : 0 ≤ ∫ z, (∑ i : ι, c i * K (v i) z) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  refine h0.trans_eq ?_
  simp_rw [hsq_eq]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, hK.integral_mul (hK.slice_mem_right (v j)) (v i)]
  simp only [star_trivial]; ring
end IsReproducingKernelOn

/-- **Uniqueness of weighted reproducing kernels.** Any two weighted reproducing kernels of
`(V, μ, w)` are equal. -/
theorem IsWeightedReproducingKernelOn.unique {V : Submodule ℝ (Ω → ℝ)} {μ : Measure Ω} {w : Ω → ℝ}
    {K₁ K₂ : Ω → Ω → ℝ} (h₁ : IsWeightedReproducingKernelOn V μ w K₁)
    (h₂ : IsWeightedReproducingKernelOn V μ w K₂) : K₁ = K₂ := by
  ext x y
  calc
    K₁ x y = K₁ y x := h₁.1 x y
    _ = ∫ z, K₂ y z * K₁ z x * w z ∂μ := (h₂.2.2.2 _ (h₁.2.1 x) y).symm
    _ = ∫ z, K₁ x z * K₂ z y * w z ∂μ :=
      integral_congr_ae (ae_of_all μ fun z ↦ by dsimp only; rw [h₁.1 x z, h₂.1 y z]; ring)
    _ = K₂ x y := h₁.2.2.2 _ (h₂.2.1 y) x
end ReproducingKernel

/-! ### Finite orthonormal-basis kernel and orthogonal projection operator -/

section OrthoKernel
variable {Ω ι : Type*} [Fintype ι]

/-- Finite sum-of-products kernel `K x y = ∑ k : ι, P k x * P k y` attached to `P : ι → Ω → ℝ`. -/
def orthoBasisKernel (P : ι → Ω → ℝ) (x y : Ω) : ℝ := ∑ k : ι, P k x * P k y
theorem orthoBasisKernel_def (P : ι → Ω → ℝ) (x y : Ω) :
    orthoBasisKernel P x y = ∑ k : ι, P k x * P k y := by rfl
@[simp, grind =] theorem orthoBasisKernel_apply (P : ι → Ω → ℝ) (x y : Ω) :
    orthoBasisKernel P x y = ∑ k : ι, P k x * P k y := by rfl
theorem orthoBasisKernel_symm (P : ι → Ω → ℝ) (x y : Ω) :
    orthoBasisKernel P x y = orthoBasisKernel P y x := by
  rw [orthoBasisKernel_apply, orthoBasisKernel_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- `orthoBasisKernel P` is positive semidefinite for any finite family `P : ι → Ω → ℝ`. -/
theorem posSemidef_orthoBasisKernel (P : ι → Ω → ℝ) :
    Matrix.PosSemidef (orthoBasisKernel P) := by
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr
    ⟨fun a b ↦ by simpa using orthoBasisKernel_symm P a b, fun {κ} _ v c ↦ ?_⟩
  have hrew : (∑ i : κ, ∑ j : κ, star (c i) * orthoBasisKernel P (v i) (v j) * c j) =
      ∑ k : ι, (∑ i : κ, c i * P k (v i)) ^ 2 := by
    calc (∑ i : κ, ∑ j : κ, star (c i) * orthoBasisKernel P (v i) (v j) * c j)
        = ∑ i : κ, ∑ j : κ, ∑ k : ι, c i * P k (v i) * (c j * P k (v j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [orthoBasisKernel_apply, star_trivial, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i : κ, ∑ k : ι, ∑ j : κ, c i * P k (v i) * (c j * P k (v j)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : ι, ∑ i : κ, ∑ j : κ, c i * P k (v i) * (c j * P k (v j)) := Finset.sum_comm
      _ = ∑ k : ι, (∑ i : κ, c i * P k (v i)) ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [sq, Finset.sum_mul_sum]
  rw [hrew]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
end OrthoKernel

section OrthoProj
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Finite orthogonal projection `proj f x = ∑ k : ι, (∫ y, f y * P k y ∂μ) * P k x`. -/
noncomputable def orthoBasisProj (μ : Measure Ω) (P : ι → Ω → ℝ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ k : ι, (∫ y, f y * P k y ∂μ) * P k x
theorem orthoBasisProj_def (μ : Measure Ω) (P : ι → Ω → ℝ) (f : Ω → ℝ) (x : Ω) :
    orthoBasisProj μ P f x = ∑ k : ι, (∫ y, f y * P k y ∂μ) * P k x := by rfl
@[simp, grind =] theorem orthoBasisProj_apply (μ : Measure Ω) (P : ι → Ω → ℝ) (f : Ω → ℝ) (x : Ω) :
    orthoBasisProj μ P f x = ∑ k : ι, (∫ y, f y * P k y ∂μ) * P k x := by rfl

/-- If `P : ι → Ω → ℝ` spans `V`, then `orthoBasisProj μ P f` belongs to `V`. -/
theorem orthoBasisProj_mem {V : Submodule ℝ (Ω → ℝ)} {μ : Measure Ω} {P : ι → Ω → ℝ}
    (hspan : Submodule.span ℝ (Set.range P) = V) (f : Ω → ℝ) :
    orthoBasisProj μ P f ∈ V := by
  have heq : orthoBasisProj μ P f = ∑ k : ι, (∫ y, f y * P k y ∂μ) • P k := by
    ext x; simp [orthoBasisProj_apply, Finset.sum_apply]
  rw [heq]
  exact Submodule.sum_mem V fun k _ ↦
    Submodule.smul_mem V _ (hspan ▸ Submodule.subset_span ⟨k, rfl⟩)

/-- If `f * P k` is `μ`-integrable for all `k`, then `f * orthoBasisKernel P x ·` is `μ`-integrable
and `orthoBasisProj μ P f x = ∫ y, f y * orthoBasisKernel P x y ∂μ`. -/
theorem orthoBasisProj_eq_integral {μ : Measure Ω} {P : ι → Ω → ℝ} {f : Ω → ℝ}
    (hf : ∀ k : ι, Integrable (fun y ↦ f y * P k y) μ) (x : Ω) :
    Integrable (fun y ↦ f y * orthoBasisKernel P x y) μ ∧
      orthoBasisProj μ P f x = ∫ y, f y * orthoBasisKernel P x y ∂μ := by
  have heq : (fun y ↦ f y * orthoBasisKernel P x y) =
      fun y ↦ ∑ k : ι, P k x * (f y * P k y) := by
    ext y; rw [orthoBasisKernel_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨heq ▸ integrable_finsetSum Finset.univ fun k _ ↦ (hf k).const_mul (P k x), ?_⟩
  rw [orthoBasisProj_apply, heq, integral_finsetSum Finset.univ fun k _ ↦ (hf k).const_mul (P k x)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, mul_comm]
end OrthoProj

section OrthonormalTheory
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

private lemma integrable_and_expansion_of_mem_span {μ : Measure Ω} {P : ι → Ω → ℝ}
    (hint : ∀ k l : ι, Integrable (fun y ↦ P k y * P l y) μ)
    (hortho : ∀ k l : ι, ∫ y, P k y * P l y ∂μ = if k = l then 1 else 0)
    {Q : Ω → ℝ} (hQ : Q ∈ Submodule.span ℝ (Set.range P)) :
    (∀ k : ι, Integrable (fun y ↦ Q y * P k y) μ) ∧
      ∀ x : Ω, ∑ k : ι, (∫ y, Q y * P k y ∂μ) * P k x = Q x := by
  induction hQ using Submodule.span_induction with
  | mem g hg => obtain ⟨l, rfl⟩ := hg; exact ⟨fun k ↦ hint l k, fun x ↦ by simp [hortho]⟩
  | zero => exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have heq (k : ι) : (fun y ↦ (g₁ + g₂) y * P k y) =
        fun y ↦ g₁ y * P k y + g₂ y * P k y := funext fun _ ↦ add_mul _ _ _
    refine ⟨fun k ↦ heq k ▸ Integrable.add (ih₁.1 k) (ih₂.1 k), fun x ↦ ?_⟩
    have hsum (k : ι) : (∫ y, (g₁ + g₂) y * P k y ∂μ) =
        (∫ y, g₁ y * P k y ∂μ) + ∫ y, g₂ y * P k y ∂μ := by
      rw [heq k, integral_add (ih₁.1 k) (ih₂.1 k)]
    simp_rw [hsum, add_mul, Finset.sum_add_distrib, ih₁.2 x, ih₂.2 x, Pi.add_apply]
  | smul c g _ ih =>
    have heq (k : ι) : (fun y ↦ (c • g) y * P k y) = fun y ↦ c * (g y * P k y) :=
      funext fun _ ↦ by simp [mul_assoc]
    refine ⟨fun k ↦ heq k ▸ (ih.1 k).const_mul c, fun x ↦ ?_⟩
    have hsmul (k : ι) : (∫ y, (c • g) y * P k y ∂μ) = c * ∫ y, g y * P k y ∂μ := by
      rw [heq k, integral_const_mul]
    simp_rw [hsmul, mul_assoc, ← Finset.mul_sum, ih.2 x, Pi.smul_apply, smul_eq_mul]

/-- **Orthonormal basis representation of the reproducing kernel.** If `P : ι → Ω → ℝ` spans `V`,
each `P k * P l` is `μ`-integrable, and `∫ y, P k y * P l y ∂μ = δ_{k,l}`, then `orthoBasisKernel P`
is the reproducing kernel of `V` with respect to `μ`. -/
theorem isReproducingKernelOn_orthoBasisKernel {V : Submodule ℝ (Ω → ℝ)} {μ : Measure Ω}
    {P : ι → Ω → ℝ} (hspan : Submodule.span ℝ (Set.range P) = V)
    (hint : ∀ k l : ι, Integrable (fun y ↦ P k y * P l y) μ)
    (hortho : ∀ k l : ι, ∫ y, P k y * P l y ∂μ = if k = l then 1 else 0) :
    IsReproducingKernelOn V μ (orthoBasisKernel P) := by
  have hmul_eq (Q : Ω → ℝ) (x : Ω) : (fun y ↦ orthoBasisKernel P x y * Q y) =
      fun y ↦ ∑ k : ι, P k x * (Q y * P k y) := by
    ext y; rw [orthoBasisKernel_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨orthoBasisKernel_symm P, fun y ↦ ?_, fun Q hQ x ↦ ?_, fun Q hQ x ↦ ?_⟩
  · have heq : (fun x ↦ orthoBasisKernel P x y) = ∑ k : ι, P k y • P k := by
      ext x; simp [orthoBasisKernel_apply, Finset.sum_apply, mul_comm]
    exact heq ▸ Submodule.sum_mem V fun k _ ↦
      Submodule.smul_mem V (P k y) (hspan ▸ Submodule.subset_span ⟨k, rfl⟩)
  · obtain ⟨hQint, _⟩ := integrable_and_expansion_of_mem_span hint hortho (hspan.symm ▸ hQ)
    exact hmul_eq Q x ▸ integrable_finsetSum Finset.univ fun k _ ↦ (hQint k).const_mul (P k x)
  · obtain ⟨hQint, hQexp⟩ := integrable_and_expansion_of_mem_span hint hortho (hspan.symm ▸ hQ)
    rw [hmul_eq Q x, integral_finsetSum Finset.univ fun k _ ↦ (hQint k).const_mul (P k x)]
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) (hQexp x)
    rw [integral_const_mul, mul_comm]

/-- On `V`, the finite orthogonal projection `orthoBasisProj μ P` acts as the identity. -/
theorem orthoBasisProj_eq_self {V : Submodule ℝ (Ω → ℝ)} {μ : Measure Ω} {P : ι → Ω → ℝ}
    (hspan : Submodule.span ℝ (Set.range P) = V)
    (hint : ∀ k l : ι, Integrable (fun y ↦ P k y * P l y) μ)
    (hortho : ∀ k l : ι, ∫ y, P k y * P l y ∂μ = if k = l then 1 else 0)
    {Q : Ω → ℝ} (hQ : Q ∈ V) :
    orthoBasisProj μ P Q = Q := by
  ext x; rw [orthoBasisProj_apply]
  exact (integrable_and_expansion_of_mem_span hint hortho (hspan.symm ▸ hQ)).2 x
end OrthonormalTheory

/-! ### Reflection-averaging and even-polynomial multivariate helpers -/

section ReflectionAveraging
open Polynomial

private noncomputable def halfAddSubPoly : ℕ → MvPolynomial (Fin 2) ℝ
  | 0 => 1
  | 1 => MvPolynomial.X 0
  | m + 2 =>
    2 * MvPolynomial.X 0 * halfAddSubPoly (m + 1) -
      (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * halfAddSubPoly m

private lemma eval_halfAddSubPoly (m : ℕ) (a b : ℝ) :
    MvPolynomial.eval ![a, b ^ 2] (halfAddSubPoly m) = ((a + b) ^ m + (a - b) ^ m) / 2 := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp [halfAddSubPoly]
    · simp only [halfAddSubPoly, MvPolynomial.eval_X, Matrix.cons_val_zero]; ring
    · have ih0 := ih k (by omega); have ih1 := ih (k + 1) (by omega)
      simp only [halfAddSubPoly, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, ih0, ih1]
      ring

private def HasWeightedDegLe (d : ℕ) (R : MvPolynomial (Fin 2) ℝ) : Prop :=
  ∀ s ∈ R.support, s 0 + 2 * s 1 ≤ d

private lemma hasWeightedDegLe_sub {d : ℕ} {R₁ R₂ : MvPolynomial (Fin 2) ℝ}
    (h₁ : HasWeightedDegLe d R₁) (h₂ : HasWeightedDegLe d R₂) :
    HasWeightedDegLe d (R₁ - R₂) := by
  intro s hs; rw [sub_eq_add_neg] at hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs₁ | hs₂
  · exact h₁ s hs₁
  · exact h₂ s (by simpa using hs₂)

private lemma hasWeightedDegLe_mul {d₁ d₂ : ℕ} {R₁ R₂ : MvPolynomial (Fin 2) ℝ}
    (h₁ : HasWeightedDegLe d₁ R₁) (h₂ : HasWeightedDegLe d₂ R₂) :
    HasWeightedDegLe (d₁ + d₂) (R₁ * R₂) := by
  intro s hs
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul R₁ R₂ hs)
  have hb₁ := h₁ s₁ hs₁; have hb₂ := h₂ s₂ hs₂
  simp only [Finsupp.coe_add, Pi.add_apply]; omega

private lemma hasWeightedDegLe_const (c : ℝ) : HasWeightedDegLe 0 (MvPolynomial.C c) := by
  intro s hs
  have hs0 : s = 0 := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hs) (by simp [MvPolynomial.coeff_C, Ne.symm hne])
  subst hs0; simp

private lemma hasWeightedDegLe_X (i : Fin 2) :
    HasWeightedDegLe (if i = 0 then 1 else 2) (MvPolynomial.X i) := by
  intro s hs; rw [MvPolynomial.support_X, Finset.mem_singleton] at hs; subst hs
  fin_cases i <;> simp

private lemma hasWeightedDegLe_halfAddSubPoly (m : ℕ) :
    HasWeightedDegLe m (halfAddSubPoly m) := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | k
    · simpa [halfAddSubPoly] using hasWeightedDegLe_const 1
    · simpa [halfAddSubPoly] using hasWeightedDegLe_X 0
    · simp only [halfAddSubPoly]
      have htwo : (2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C 2 :=
        (map_ofNat MvPolynomial.C 2).symm
      have hX0 : HasWeightedDegLe 1 (MvPolynomial.X 0) := hasWeightedDegLe_X 0
      have hterm1 : HasWeightedDegLe (k + 2)
          (2 * MvPolynomial.X 0 * halfAddSubPoly (k + 1)) := by
        rw [htwo]
        have h2X : HasWeightedDegLe 1 (MvPolynomial.C 2 * MvPolynomial.X 0) := by
          simpa using hasWeightedDegLe_mul (hasWeightedDegLe_const 2) hX0
        exact fun s hs ↦ (hasWeightedDegLe_mul h2X (ih (k + 1) (by omega)) s hs).trans (by omega)
      have hterm2 : HasWeightedDegLe (k + 2)
          ((MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) * halfAddSubPoly k) := by
        have hX0sq : HasWeightedDegLe 2 (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
          rw [sq]; exact hasWeightedDegLe_mul hX0 hX0
        have hquad := hasWeightedDegLe_sub hX0sq (hasWeightedDegLe_X 1)
        exact fun s hs ↦ (hasWeightedDegLe_mul hquad (ih k (by omega)) s hs).trans (by omega)
      exact hasWeightedDegLe_sub hterm1 hterm2

/-- **Reflection-averaging bivariate polynomial representation.** For every univariate polynomial
`p : ℝ[X]`, there exists `Q : MvPolynomial (Fin 2) ℝ` of `(1, 2)`-weighted degree at most
`p.natDegree` (`∀ s ∈ Q.support, s 0 + 2 * s 1 ≤ p.natDegree`) such that
`(p.eval (a + b) + p.eval (a - b)) / 2 = MvPolynomial.eval ![a, b ^ 2] Q` for all `a b : ℝ`. -/
theorem exists_mvPolynomial_half_add_sub (p : ℝ[X]) :
    ∃ Q : MvPolynomial (Fin 2) ℝ,
      (∀ s ∈ Q.support, s 0 + 2 * s 1 ≤ p.natDegree) ∧
        ∀ a b : ℝ, (p.eval (a + b) + p.eval (a - b)) / 2 = MvPolynomial.eval ![a, b ^ 2] Q := by
  let Q : MvPolynomial (Fin 2) ℝ :=
    ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * halfAddSubPoly m
  refine ⟨Q, fun s hs ↦ ?_, fun a b ↦ ?_⟩
  · obtain ⟨m, hm, hsm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
    have hdeg_m : m ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp m hm
    exact (hasWeightedDegLe_mul (hasWeightedDegLe_const (p.coeff m))
      (hasWeightedDegLe_halfAddSubPoly m) s hsm).trans (by omega)
  · simp only [Q, map_sum, map_mul, MvPolynomial.eval_C, eval_halfAddSubPoly]
    rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
      ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma coeff_comp_neg_X (p : ℝ[X]) (m : ℕ) :
    (p.comp (-X)).coeff m = (-1 : ℝ) ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ih₁, ih₂, mul_add]
  | monomial n c =>
    rw [Polynomial.monomial_comp]
    have hpow : (-X : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) * X ^ n := by
      rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← map_pow]
    rw [hpow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases hnm : n = m
    · subst hnm; simp; ring
    · simp [Ne.symm hnm]

/-- **Even-polynomial square decomposition.** If `p : ℝ[X]` is even (`p.comp (-X) = p`), there
exists `q : ℝ[X]` with `2 * q.natDegree ≤ p.natDegree` such that `p.eval u = q.eval (u ^ 2)` for
all `u : ℝ`. -/
theorem exists_even_pow_decomp {p : ℝ[X]} (hp : p.comp (-X) = p) :
    ∃ q : ℝ[X], 2 * q.natDegree ≤ p.natDegree ∧ ∀ u : ℝ, p.eval u = q.eval (u ^ 2) := by
  have heven_supp : ∀ m ∈ p.support, Even m := by
    intro m hm
    rcases Nat.even_or_odd m with hev | hodd
    · exact hev
    · exfalso
      have hc := congrArg (fun r : ℝ[X] ↦ r.coeff m) hp
      rw [coeff_comp_neg_X, hodd.neg_one_pow] at hc
      exact (Polynomial.mem_support_iff.mp hm) (by linarith)
  let q : ℝ[X] := ∑ m ∈ p.support, Polynomial.monomial (m / 2) (p.coeff m)
  refine ⟨q, ?_, fun u ↦ ?_⟩
  · have hqdeg : q.natDegree ≤ p.natDegree / 2 := by
      refine (Polynomial.natDegree_sum_le p.support _).trans (Finset.sup_le fun m hm ↦ ?_)
      exact (Polynomial.natDegree_monomial_le _).trans
        (Nat.div_le_div_right (Polynomial.le_natDegree_of_mem_supp m hm))
    omega
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Polynomial.eval_monomial, ← pow_mul, Nat.two_mul_div_two_of_even (heven_supp m hm)]
end ReflectionAveraging

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
section MatrixWitnesses
open Matrix

/-- Negative `[Nontrivial]` witness for `IsStrictlyPosDefOnDomain`: on any nontrivial domain `Ω`,
no constant function `t ↦ c` lies in $\mathrm{S}\Phi(\Omega)$. -/
theorem not_isStrictlyPosDefOnDomain_const {Ω : Type*} [Nontrivial Ω] (cosDist : Ω → Ω → ℝ)
    (c : ℝ) : ¬ IsStrictlyPosDefOnDomain cosDist (fun _ ↦ c) :=
  fun hf ↦ Matrix.not_isStrictlyPosDef_const c hf.isStrictlyPosDef

/-- Strict separation `[Nontrivial]` witness for `IsPosDefOnDomain` vs. `IsStrictlyPosDefOnDomain`:
on any nontrivial domain `Ω`, the constant profile `t ↦ 1` lies in
$\Phi(\Omega) \setminus \mathrm{S}\Phi(\Omega)$. -/
theorem exists_isPosDefOnDomain_witness {Ω : Type*} [Nontrivial Ω] (cosDist : Ω → Ω → ℝ) :
    ∃ f : ℝ → ℝ, IsPosDefOnDomain cosDist f ∧ ¬ IsStrictlyPosDefOnDomain cosDist f :=
  ⟨fun _ ↦ 1, IsPosDefOnDomain.one, not_isStrictlyPosDefOnDomain_const cosDist 1⟩

/-- Negative `[Nontrivial]` witness for `IsPosDefOnDomain`: on any nontrivial domain `Ω`, no
strictly negative constant function `t ↦ c` (`c < 0`) lies in $\Phi(\Omega)$. -/
theorem not_isPosDefOnDomain_const_of_neg {Ω : Type*} [Nontrivial Ω] (cosDist : Ω → Ω → ℝ)
    {c : ℝ} (hc : c < 0) : ¬ IsPosDefOnDomain cosDist (fun _ ↦ c) := by
  intro hf
  obtain ⟨x₀, _, _⟩ := exists_pair_ne Ω
  have hinj : Function.Injective (fun _ : Fin 1 ↦ x₀) := fun i j _ ↦ Subsingleton.elim i j
  have hnn : 0 ≤ cosDistMatrix cosDist (fun _ ↦ c) (fun _ ↦ x₀) 0 0 :=
    (hf.2 1 (fun _ ↦ x₀) hinj).diag_nonneg
  simp only [cosDistMatrix_apply] at hnn; linarith

/-- Positive `[Nontrivial]` witness for `IsStrictlyPosDefOnDomain`: on the nontrivial compact
interval `Set.Icc (-1 : ℝ) 1` with cosine-distance kernel `(x, y) ↦ (x : ℝ) * (y : ℝ)`, the
exponential profile `Real.exp` lies in $\mathrm{S}\Phi(\Omega)$. -/
theorem isStrictlyPosDefOnDomain_exp_Icc :
    IsStrictlyPosDefOnDomain (fun x y : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ) * (y : ℝ)) Real.exp := by
  rw [isStrictlyPosDefOnDomain_iff_sum_pos (fun x y ↦ mul_comm _ _)]
  refine ⟨Real.continuous_exp.continuousOn, fun N x hx c hc ↦ ?_⟩
  let v : Fin N → ℝ := fun i ↦ (x i : ℝ)
  have hv : Function.Injective v := Subtype.coe_injective.comp hx
  have hnot_all_zero : ∃ k : Fin N, ∑ i : Fin N, c i * v i ^ (k : ℕ) ≠ 0 := by
    by_contra! hall; exact hc (Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hv hall)
  obtain ⟨k₀, hk₀⟩ := hnot_all_zero
  let term : ℕ → ℝ := fun k ↦ (∑ i : Fin N, c i * v i ^ k) ^ 2 / (Nat.factorial k : ℝ)
  have hterm_eq (k : ℕ) : term k = ∑ i : Fin N, ∑ j : Fin N,
      c i * c j * ((v i * v j) ^ k / (Nat.factorial k : ℝ)) := by
    dsimp only [term]; rw [sq, div_eq_mul_inv, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
  have hhasSum : HasSum term
      (∑ i : Fin N, ∑ j : Fin N, c i * Real.exp ((x i : ℝ) * (x j : ℝ)) * c j) := by
    rw [funext hterm_eq]
    refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
    have hexp : HasSum (fun k : ℕ ↦ (v i * v j) ^ k / (Nat.factorial k : ℝ))
        (Real.exp (v i * v j)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial (v i * v j)).hasSum
    simpa [v, mul_assoc, mul_left_comm, mul_comm] using hexp.mul_left (c i * c j)
  rw [← hhasSum.tsum_eq]
  refine hhasSum.summable.tsum_pos (fun k ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
    (k₀ : ℕ) ?_
  exact div_pos (sq_pos_of_ne_zero hk₀) (Nat.cast_pos.mpr (Nat.factorial_pos _))
end MatrixWitnesses

/-- Positive and negative `[Nontrivial]` witnesses for `IsReproducingKernelOn`: on `[Nontrivial ℝ]`
with measure `δ_0 + δ_1` and the 2-dimensional affine polynomial submodule spanned by `1 - x` and
`x`, the kernel `(x, y) ↦ (1 - x) * (1 - y) + x * y` is a reproducing kernel whereas `0` is not. -/
theorem exists_and_not_isReproducingKernelOn_witness :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 1
    let P : Fin 2 → ℝ → ℝ := ![fun x ↦ 1 - x, fun x ↦ x]
    let V : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range P)
    IsReproducingKernelOn V μ (fun x y ↦ (1 - x) * (1 - y) + x * y) ∧
      ¬ IsReproducingKernelOn V μ 0 := by
  intro μ P V
  have hdirac (a : ℝ) (k l : Fin 2) : Integrable (fun y ↦ P k y * P l y) (Measure.dirac a) :=
    integrable_dirac eNorm_lt_top
  have hortho (k l : Fin 2) : ∫ y, P k y * P l y ∂μ = if k = l then 1 else 0 := by
    rw [integral_add_measure (hdirac 0 k l) (hdirac 1 k l), integral_dirac, integral_dirac]
    fin_cases k <;> fin_cases l <;> simp [P]
  have hK : IsReproducingKernelOn V μ (orthoBasisKernel P) :=
    isReproducingKernelOn_orthoBasisKernel rfl (fun k l ↦ (hdirac 0 k l).add_measure (hdirac 1 k l))
      hortho
  have hK_eq : orthoBasisKernel P = fun x y : ℝ ↦ (1 - x) * (1 - y) + x * y := by
    ext x y; simp [orthoBasisKernel_apply, Fin.sum_univ_two, P]
  rw [hK_eq] at hK
  refine ⟨hK, fun h0 ↦ ?_⟩
  have hval := congrFun (congrFun (hK.unique h0) 0) 0
  norm_num at hval
end Witnesses

end Papers.arxiv_2204_05696
