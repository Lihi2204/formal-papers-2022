/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Geometry.Riemannian.EllipsoidGeometry

import PaperLib.Geometry.Riemannian.OrientationCoverSpectrum

/-!
# Lichnerowicz Eigenvalue Bound and Ellipsoid Gaussian Curvature Extremes

Formalization of Sections 1 and 2 of Anandateertha Mangasuli and Aditya Tiwari,
*On the eigenvalues of the Laplacian on ellipsoids obtained as perturbation of unit sphere*:

1. **Lichnerowicz theorem (Theorem 1.1)**: `lichnerowicz_firstLaplaceEigenvalue`,
   `ellipsoid_laplaceEigenvalue_one_ge_of_curvature_ge`, and the Gaussian-curvature specialization
   `ellipsoid_laplaceEigenvalue_one_ge_sphere_of_curvature_ge_one`.
2. **Ellipsoid curvature extrema (Section 2.1, Eq. (1))**: `minGaussianCurvature`,
   `maxGaussianCurvature`, `gaussianCurvature_ellipsoid_bounds`, `minGaussianCurvature_ellipsoid`,
   and `maxGaussianCurvature_ellipsoid` (`K_{min} = C² / (A² B²)` and `K_{max} = A² / (B² C²)`
   for `A ≥ B ≥ C > 0`).
3. **Curvature conditions `K_{min} ≥ 1` (Eqs. (2)–(4))**:
   `curvature_biaxial_type_abb_iff`, `curvature_biaxial_type_aab_iff`, and
   `curvature_triaxial_iff`.
4. **Perturbation families (Eqs. (5)–(8))**:
   `curvature_perturbed_abc_implies`, `curvature_perturbed_abb_iff_sharp`,
   `curvature_perturbed_aab_iff`, `minGaussianCurvature_perturbed_triaxial_eq`,
   `curvature_perturbed_triaxial_iff`, and compiling counterexamples `counterexample_bi1` and
   `counterexample_triaxial_kmin_formula`.

## Main declarations

* `Papers.arxiv_2201_07015.lichnerowicz_firstLaplaceEigenvalue`,
  `Papers.arxiv_2201_07015.ellipsoid_laplaceEigenvalue_one_ge_of_curvature_ge`,
  `Papers.arxiv_2201_07015.ellipsoid_laplaceEigenvalue_one_ge_sphere_of_curvature_ge_one`.
* `Papers.arxiv_2201_07015.minGaussianCurvature`, `Papers.arxiv_2201_07015.maxGaussianCurvature`,
  `Papers.arxiv_2201_07015.minGaussianCurvature_ellipsoid`,
  `Papers.arxiv_2201_07015.maxGaussianCurvature_ellipsoid`.
* `Papers.arxiv_2201_07015.curvature_biaxial_type_abb_iff`,
  `Papers.arxiv_2201_07015.curvature_biaxial_type_aab_iff`,
  `Papers.arxiv_2201_07015.curvature_triaxial_iff`.
* `Papers.arxiv_2201_07015.curvature_perturbed_abc_implies`,
  `Papers.arxiv_2201_07015.curvature_perturbed_abb_iff_sharp`,
  `Papers.arxiv_2201_07015.counterexample_bi1`,
  `Papers.arxiv_2201_07015.curvature_perturbed_aab_iff`,
  `Papers.arxiv_2201_07015.minGaussianCurvature_perturbed_triaxial_eq`,
  `Papers.arxiv_2201_07015.counterexample_triaxial_kmin_formula`,
  `Papers.arxiv_2201_07015.curvature_perturbed_triaxial_iff`.

## Source correspondence

Corresponds to Sections 1 and 2 of `main.tex` (`arXiv:2201.07015v3`):
* Section 1, Theorem 1.1 (`main.tex:34-40`, `main.tex:50`): `lichnerowicz_firstLaplaceEigenvalue`,
  `ellipsoid_laplaceEigenvalue_one_ge_sphere_of_curvature_ge_one`.
* Section 2.1, Eq. (1) (`main.tex:57-73`): `minGaussianCurvature`, `maxGaussianCurvature`,
  `gaussianCurvature_ellipsoid_bounds`, `minGaussianCurvature_ellipsoid`,
  `maxGaussianCurvature_ellipsoid`.
* Section 2.2, Eqs. (2)–(4) (`main.tex:75-91`):
  `curvature_biaxial_type_abb_iff`, `curvature_biaxial_type_aab_iff`, `curvature_triaxial_iff`.
* Section 2.3, Eqs. (5)–(8) (`main.tex:95-129`):
  `curvature_perturbed_abc_implies`, `curvature_perturbed_abb_iff_sharp`,
  `curvature_perturbed_aab_iff`, `minGaussianCurvature_perturbed_triaxial_eq`,
  `curvature_perturbed_triaxial_iff`.

## Formalization Notes

* Eq. (6) (`main.tex:108-113`) prints `α / β < ε < -1 / β` for `0 > α > β`;
  witnessed false by `counterexample_bi1` at `(α, β, ε) = (-1, -2, 1 / 10)` and sharply repaired
  in `curvature_perturbed_abb_iff_sharp` (`0 < ε < -1 / β`).
* The formula in Section 2.3.3 (`main.tex:125`) prints `(1 + γ ε)²` in place of `(1 + α ε)²` in
  the denominator of `K_{min}(ε)`; witnessed false by `counterexample_triaxial_kmin_formula` at
  `(α, β, γ, ε) = (-1, -2, -3, 1 / 10)`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module
  Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold TauCeti

namespace Papers.arxiv_2201_07015

/-! ### 1. Lichnerowicz First-Eigenvalue Bound -/

section LichnerowiczSection

/-- **Lichnerowicz theorem**: on a compact connected boundaryless smooth Riemannian manifold
`(M, g)` of dimension `n ≥ 2` satisfying `Ric_g(x)(v, v) ≥ k ‖v‖²` for some `k : ℝ`, both the
first smooth nonzero eigenvalue `firstLaplaceEigenvalue I M` and the variational eigenvalue
`laplaceEigenvalue I M 1` satisfy `λ₁ ≥ (n / (n - 1)) * k`. -/
theorem lichnerowicz_firstLaplaceEigenvalue
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℝ)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      k * ‖v‖ ^ 2 ≤ (CovariantDerivative.leviCivitaConnection I M).ricciTensor x v v) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * k ≤
        firstLaplaceEigenvalue I M ∧
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)) * k ≤
        laplaceEigenvalue I M 1 :=
  TauCeti.Manifold.lichnerowicz_firstLaplaceEigenvalue_unoriented hn k hRic

/-- **Ellipsoid first-eigenvalue Lichnerowicz bound (`K ≥ k`)**: every closed ellipsoid
`E_{A,B,C}` with Gaussian curvature everywhere `≥ k` satisfies `2 * k ≤ λ₁(E_{A,B,C})`. -/
theorem ellipsoid_laplaceEigenvalue_one_ge_of_curvature_ge
    {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (k : ℝ)
    (hK : ∀ p : Ellipsoid hA hB hC, k ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p) :
    2 * k ≤ laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) 1 := by
  let _ : MeasurableSpace (Ellipsoid hA hB hC) := borel (Ellipsoid hA hB hC)
  let _ : BorelSpace (Ellipsoid hA hB hC) := ⟨rfl⟩
  have hn : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [finrank_euclideanSpace_fin]
  have hRic : ∀ (x : Ellipsoid hA hB hC) (v : TangentSpace (𝓡 2) x),
      k * ‖v‖ ^ 2 ≤
        (CovariantDerivative.leviCivitaConnection (𝓡 2) (Ellipsoid hA hB hC)).ricciTensor x v v :=
    fun x v ↦ by
      rw [ricciTensor_eq_gaussianCurvature_smul (𝓡 2) (Ellipsoid hA hB hC)
        (by rw [finrank_euclideanSpace_fin]) x v v, real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (hK x) (sq_nonneg ‖v‖)
  have hlich := (lichnerowicz_firstLaplaceEigenvalue hn k hRic).2
  have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) /
      ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1)) * k = 2 * k := by
    rw [finrank_euclideanSpace_fin]; norm_num
  rwa [hdim] at hlich

/-- **Ellipsoid first-eigenvalue comparison (`K ≥ 1`)**: every closed ellipsoid `E_{A,B,C}` with
Gaussian curvature everywhere `≥ 1` satisfies `λ₁(E_{A,B,C}) ≥ λ₁(S²) = 2`. -/
theorem ellipsoid_laplaceEigenvalue_one_ge_sphere_of_curvature_ge_one
    {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hK : ∀ p : Ellipsoid hA hB hC, 1 ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p) :
    laplaceEigenvalue (𝓡 2) UnitSphereTwo 1 ≤
      laplaceEigenvalue (𝓡 2) (Ellipsoid hA hB hC) 1 := by
  have hs1 : laplaceEigenvalue (𝓡 2) UnitSphereTwo 1 = 2 := by
    have h := laplaceEigenvalue_sphere_two 1 0 (by decide)
    norm_num at h
    exact h
  rw [hs1]
  simpa using ellipsoid_laplaceEigenvalue_one_ge_of_curvature_ge hA hB hC 1 hK

end LichnerowiczSection

/-! ### 2. Minimum and Maximum Gaussian Curvature on Ellipsoids -/

section GaussianCurvatureExtrema

section GeneralCurvatureBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Infimum of Gaussian curvature over the Riemannian manifold `M`. -/
@[expose] def minGaussianCurvature : ℝ :=
  sInf (Set.range (gaussianCurvature I M))

/-- Supremum of Gaussian curvature over the Riemannian manifold `M`. -/
@[expose] def maxGaussianCurvature : ℝ :=
  sSup (Set.range (gaussianCurvature I M))

/-- Definitional formula for `minGaussianCurvature`. -/
theorem minGaussianCurvature_def :
    minGaussianCurvature I M = sInf (Set.range (gaussianCurvature I M)) :=
  (rfl)

/-- Definitional formula for `maxGaussianCurvature`. -/
theorem maxGaussianCurvature_def :
    maxGaussianCurvature I M = sSup (Set.range (gaussianCurvature I M)) :=
  (rfl)

end GeneralCurvatureBounds

section EllipsoidExtrema

private lemma single_mem_unitSphereTwo (i : Fin 3) :
    EuclideanSpace.single i (1 : ℝ) ∈ Metric.sphere (0 : EllipsoidAmbient) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]

/-- Pointwise Gaussian curvature bounds `C² / (A² B²) ≤ K(p) ≤ A² / (B² C²)` on every ellipsoid
`Ellipsoid hA hB hC` ordered by `0 < C ≤ B ≤ A`. -/
theorem gaussianCurvature_ellipsoid_bounds {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hCB : C ≤ B) (hBA : B ≤ A)
    (p : Ellipsoid hA hB hC) :
    C ^ 2 / (A ^ 2 * B ^ 2) ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p ∧
      gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p ≤ A ^ 2 / (B ^ 2 * C ^ 2) := by
  rw [gaussianCurvature_ellipsoid]
  let x : ℝ := ellipsoidCoe p 0
  let y : ℝ := ellipsoidCoe p 1
  let z : ℝ := ellipsoidCoe p 2
  let u : ℝ := (x / A) ^ 2
  let v : ℝ := (y / B) ^ 2
  let w : ℝ := (z / C) ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hv : 0 ≤ v := sq_nonneg _
  have hw : 0 ≤ w := sq_nonneg _
  have hsum : u + v + w = 1 := by
    simpa [u, v, w, x, y, z, ellipsoidQuad_def] using ellipsoidQuad_ellipsoidCoe p
  have hS : x ^ 2 / A ^ 4 + y ^ 2 / B ^ 4 + z ^ 2 / C ^ 4 =
      u / A ^ 2 + v / B ^ 2 + w / C ^ 2 := by
    dsimp only [u, v, w]
    field_simp [hA.ne', hB.ne', hC.ne']
  have hCA : C ≤ A := hCB.trans hBA
  have hA2_pos : 0 < A ^ 2 := sq_pos_of_pos hA
  have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB
  have hC2_pos : 0 < C ^ 2 := sq_pos_of_pos hC
  have hAB2 : B ^ 2 ≤ A ^ 2 := by nlinarith
  have hCB2 : C ^ 2 ≤ B ^ 2 := by nlinarith
  have hCA2 : C ^ 2 ≤ A ^ 2 := by nlinarith
  have hinv_AB : 1 / A ^ 2 ≤ 1 / B ^ 2 := one_div_le_one_div_of_le hB2_pos hAB2
  have hinv_BC : 1 / B ^ 2 ≤ 1 / C ^ 2 := one_div_le_one_div_of_le hC2_pos hCB2
  have hinv_AC : 1 / A ^ 2 ≤ 1 / C ^ 2 := one_div_le_one_div_of_le hC2_pos hCA2
  have hS_lo : 1 / A ^ 2 ≤ u / A ^ 2 + v / B ^ 2 + w / C ^ 2 := by
    have h1 : u / A ^ 2 = u * (1 / A ^ 2) := by ring
    have h2 : v / B ^ 2 = v * (1 / B ^ 2) := by ring
    have h3 : w / C ^ 2 = w * (1 / C ^ 2) := by ring
    rw [h1, h2, h3]
    have hv' : v * (1 / A ^ 2) ≤ v * (1 / B ^ 2) := mul_le_mul_of_nonneg_left hinv_AB hv
    have hw' : w * (1 / A ^ 2) ≤ w * (1 / C ^ 2) := mul_le_mul_of_nonneg_left hinv_AC hw
    have hid : 1 / A ^ 2 = u * (1 / A ^ 2) + v * (1 / A ^ 2) + w * (1 / A ^ 2) := by
      rw [← add_mul, ← add_mul, hsum, one_mul]
    linarith
  have hS_hi : u / A ^ 2 + v / B ^ 2 + w / C ^ 2 ≤ 1 / C ^ 2 := by
    have h1 : u / A ^ 2 = u * (1 / A ^ 2) := by ring
    have h2 : v / B ^ 2 = v * (1 / B ^ 2) := by ring
    have h3 : w / C ^ 2 = w * (1 / C ^ 2) := by ring
    rw [h1, h2, h3]
    have hu' : u * (1 / A ^ 2) ≤ u * (1 / C ^ 2) := mul_le_mul_of_nonneg_left hinv_AC hu
    have hv' : v * (1 / B ^ 2) ≤ v * (1 / C ^ 2) := mul_le_mul_of_nonneg_left hinv_BC hv
    have hid : 1 / C ^ 2 = u * (1 / C ^ 2) + v * (1 / C ^ 2) + w * (1 / C ^ 2) := by
      rw [← add_mul, ← add_mul, hsum, one_mul]
    linarith
  have hS_pos : 0 < u / A ^ 2 + v / B ^ 2 + w / C ^ 2 := by
    exact lt_of_lt_of_le (one_div_pos.mpr hA2_pos) hS_lo
  have hS2_lo : (1 / A ^ 2) ^ 2 ≤ (u / A ^ 2 + v / B ^ 2 + w / C ^ 2) ^ 2 :=
    pow_le_pow_left₀ (one_div_nonneg.mpr hA2_pos.le) hS_lo 2
  have hS2_hi : (u / A ^ 2 + v / B ^ 2 + w / C ^ 2) ^ 2 ≤ (1 / C ^ 2) ^ 2 :=
    pow_le_pow_left₀ hS_pos.le hS_hi 2
  have hden_lo : B ^ 2 * C ^ 2 / A ^ 2 ≤
      A ^ 2 * B ^ 2 * C ^ 2 * (x ^ 2 / A ^ 4 + y ^ 2 / B ^ 4 + z ^ 2 / C ^ 4) ^ 2 := by
    rw [hS]
    have hmul := mul_le_mul_of_nonneg_left hS2_lo (by positivity : 0 ≤ A ^ 2 * B ^ 2 * C ^ 2)
    have hid : A ^ 2 * B ^ 2 * C ^ 2 * (1 / A ^ 2) ^ 2 = B ^ 2 * C ^ 2 / A ^ 2 := by
      field_simp [hA.ne']
    linarith
  have hden_hi :
      A ^ 2 * B ^ 2 * C ^ 2 * (x ^ 2 / A ^ 4 + y ^ 2 / B ^ 4 + z ^ 2 / C ^ 4) ^ 2 ≤
        A ^ 2 * B ^ 2 / C ^ 2 := by
    rw [hS]
    have hmul := mul_le_mul_of_nonneg_left hS2_hi (by positivity : 0 ≤ A ^ 2 * B ^ 2 * C ^ 2)
    have hid : A ^ 2 * B ^ 2 * C ^ 2 * (1 / C ^ 2) ^ 2 = A ^ 2 * B ^ 2 / C ^ 2 := by
      field_simp [hC.ne']
    linarith
  have hden_pos :
      0 < A ^ 2 * B ^ 2 * C ^ 2 * (x ^ 2 / A ^ 4 + y ^ 2 / B ^ 4 + z ^ 2 / C ^ 4) ^ 2 := by
    rw [hS]
    positivity
  have hden_lo_pos : 0 < B ^ 2 * C ^ 2 / A ^ 2 := by positivity
  constructor
  · have hinv := one_div_le_one_div_of_le hden_pos hden_hi
    have hid : 1 / (A ^ 2 * B ^ 2 / C ^ 2) = C ^ 2 / (A ^ 2 * B ^ 2) := by
      field_simp [hA.ne', hB.ne', hC.ne']
    linarith
  · have hinv := one_div_le_one_div_of_le hden_lo_pos hden_lo
    have hid : 1 / (B ^ 2 * C ^ 2 / A ^ 2) = A ^ 2 / (B ^ 2 * C ^ 2) := by
      field_simp [hA.ne', hB.ne', hC.ne']
    linarith

/-- Attainment of `A² / (B² C²)` at the axis pole `(A, 0, 0)` of `Ellipsoid hA hB hC`. -/
theorem exists_gaussianCurvature_ellipsoid_pole_x {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    ∃ p : Ellipsoid hA hB hC,
      gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p = A ^ 2 / (B ^ 2 * C ^ 2) := by
  let u : UnitSphereTwo := ⟨EuclideanSpace.single 0 (1 : ℝ), single_mem_unitSphereTwo 0⟩
  let p : Ellipsoid hA hB hC := WithMetric.toWithMetric (ellipsoidMetric hA hB hC) u
  refine ⟨p, ?_⟩
  rw [gaussianCurvature_ellipsoid]
  have hx0 : ellipsoidCoe p 0 = A := by simp [p, u]
  have hx1 : ellipsoidCoe p 1 = 0 := by simp [p, u]
  have hx2 : ellipsoidCoe p 2 = 0 := by simp [p, u]
  rw [hx0, hx1, hx2]
  norm_num
  field_simp [hA.ne', hB.ne', hC.ne']

/-- Attainment of `C² / (A² B²)` at the axis pole `(0, 0, C)` of `Ellipsoid hA hB hC`. -/
theorem exists_gaussianCurvature_ellipsoid_pole_z {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    ∃ p : Ellipsoid hA hB hC,
      gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p = C ^ 2 / (A ^ 2 * B ^ 2) := by
  let u : UnitSphereTwo := ⟨EuclideanSpace.single 2 (1 : ℝ), single_mem_unitSphereTwo 2⟩
  let p : Ellipsoid hA hB hC := WithMetric.toWithMetric (ellipsoidMetric hA hB hC) u
  refine ⟨p, ?_⟩
  rw [gaussianCurvature_ellipsoid]
  have hx0 : ellipsoidCoe p 0 = 0 := by simp [p, u]
  have hx1 : ellipsoidCoe p 1 = 0 := by simp [p, u]
  have hx2 : ellipsoidCoe p 2 = C := by simp [p, u]
  rw [hx0, hx1, hx2]
  norm_num
  field_simp [hA.ne', hB.ne', hC.ne']

/-- Exact minimum Gaussian curvature `K_{min}(E_{A,B,C}) = C² / (A² B²)` for `0 < C ≤ B ≤ A`. -/
theorem minGaussianCurvature_ellipsoid {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hCB : C ≤ B) (hBA : B ≤ A) :
    minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) = C ^ 2 / (A ^ 2 * B ^ 2) := by
  obtain ⟨p₀, hp₀⟩ := exists_gaussianCurvature_ellipsoid_pole_z hA hB hC
  have hbdd : BddBelow (Set.range (gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC))) :=
    ⟨C ^ 2 / (A ^ 2 * B ^ 2), by
      rintro _ ⟨p, rfl⟩
      exact (gaussianCurvature_ellipsoid_bounds hA hB hC hCB hBA p).1⟩
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) ?_)
  · exact (csInf_le hbdd ⟨p₀, rfl⟩).trans_eq hp₀
  · rintro _ ⟨p, rfl⟩
    exact (gaussianCurvature_ellipsoid_bounds hA hB hC hCB hBA p).1

/-- Exact maximum Gaussian curvature `K_{max}(E_{A,B,C}) = A² / (B² C²)` for `0 < C ≤ B ≤ A`. -/
theorem maxGaussianCurvature_ellipsoid {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hCB : C ≤ B) (hBA : B ≤ A) :
    maxGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) = A ^ 2 / (B ^ 2 * C ^ 2) := by
  obtain ⟨p₀, hp₀⟩ := exists_gaussianCurvature_ellipsoid_pole_x hA hB hC
  have hbdd : BddAbove (Set.range (gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC))) :=
    ⟨A ^ 2 / (B ^ 2 * C ^ 2), by
      rintro _ ⟨p, rfl⟩
      exact (gaussianCurvature_ellipsoid_bounds hA hB hC hCB hBA p).2⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨p, rfl⟩
    exact (gaussianCurvature_ellipsoid_bounds hA hB hC hCB hBA p).2
  · exact hp₀.symm.trans_le (le_csSup hbdd ⟨p₀, rfl⟩)

/-- Pointwise `K ≥ 1` on `Ellipsoid hA hB hC` (`0 < C ≤ B ≤ A`) is equivalent to
`1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC)`. -/
theorem one_le_gaussianCurvature_ellipsoid_iff {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hCB : C ≤ B) (hBA : B ≤ A) :
    (∀ p : Ellipsoid hA hB hC, 1 ≤ gaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) p) ↔
      1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) := by
  rw [minGaussianCurvature_ellipsoid hA hB hC hCB hBA]
  constructor
  · intro h
    obtain ⟨p₀, hp₀⟩ := exists_gaussianCurvature_ellipsoid_pole_z hA hB hC
    exact hp₀ ▸ h p₀
  · intro h p
    exact h.trans (gaussianCurvature_ellipsoid_bounds hA hB hC hCB hBA p).1

end EllipsoidExtrema

end GaussianCurvatureExtrema

/-! ### 3. Necessary and Sufficient Curvature Bounds (Eqs. (2)–(4)) -/

section CurvatureConditions

/-- Biaxial `E_{A,B,B}` minimum Gaussian curvature formula (`K_{min} = 1 / A²`) and equivalence:
for `A > B > 0`, `K_{min}(E_{A,B,B}) ≥ 1 ↔ A ≤ 1`. -/
theorem curvature_biaxial_type_abb_iff {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hBA : B < A) :
    minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hB) = 1 / A ^ 2 ∧
      (1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hB) ↔ A ≤ 1) := by
  have hk : minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hB) = 1 / A ^ 2 := by
    rw [minGaussianCurvature_ellipsoid hA hB hB le_rfl hBA.le]
    field_simp [hB.ne']
  refine ⟨hk, ?_⟩
  rw [hk, one_le_div (sq_pos_of_pos hA)]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Biaxial `E_{A,A,B}` minimum Gaussian curvature formula (`K_{min} = B² / A⁴`) and equivalence:
for `A > B > 0`, `K_{min}(E_{A,A,B}) ≥ 1 ↔ A ≤ 1 ∧ A² ≤ B`. -/
theorem curvature_biaxial_type_aab_iff {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hBA : B < A) :
    minGaussianCurvature (𝓡 2) (Ellipsoid hA hA hB) = B ^ 2 / A ^ 4 ∧
      (1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hA hB) ↔ A ≤ 1 ∧ A ^ 2 ≤ B) := by
  have hk : minGaussianCurvature (𝓡 2) (Ellipsoid hA hA hB) = B ^ 2 / A ^ 4 := by
    rw [minGaussianCurvature_ellipsoid hA hA hB hBA.le le_rfl]
    ring
  refine ⟨hk, ?_⟩
  rw [hk, one_le_div (by positivity : 0 < A ^ 4)]
  constructor
  · intro h
    have hAB : A ^ 2 ≤ B := by
      have : (A ^ 2) ^ 2 ≤ B ^ 2 := by linarith
      nlinarith
    have hA1 : A ^ 2 ≤ A := by linarith
    exact ⟨by nlinarith, hAB⟩
  · rintro ⟨-, hAB⟩
    have : (A ^ 2) ^ 2 ≤ B ^ 2 := by nlinarith
    linarith

/-- Triaxial `E_{A,B,C}` curvature condition: for `A > B > C > 0`,
`K_{min}(E_{A,B,C}) ≥ 1 ↔ A ≤ 1 ∧ A * B ≤ C`. -/
theorem curvature_triaxial_iff {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hCB : C < B) (hBA : B < A) :
    1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) ↔ A ≤ 1 ∧ A * B ≤ C := by
  rw [minGaussianCurvature_ellipsoid hA hB hC hCB.le hBA.le,
    one_le_div (by positivity : 0 < A ^ 2 * B ^ 2)]
  constructor
  · intro h
    have hAB : A * B ≤ C := by nlinarith
    have hAB_lt : A * B < B := by linarith
    exact ⟨by nlinarith, hAB⟩
  · rintro ⟨-, hAB⟩
    have hsq : (A * B) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (mul_pos hA hB).le hAB 2
    linarith [show (A * B) ^ 2 = A ^ 2 * B ^ 2 by ring]

end CurvatureConditions

/-! ### 4. Perturbed Ellipsoid Curvature Criteria and Source Discrepancy Witnesses -/

section PerturbedCurvatureConditions

/-- Necessary parameter ordering for `E_{1+αε, 1+βε, 1+γε}` (`0 < C < B < A`,
`K_{min} ≥ 1`, `ε > 0`): `0 ≥ α > β > γ > -1 / ε`. -/
theorem curvature_perturbed_abc_implies {α β γ ε : ℝ} (hε : 0 < ε)
    (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε)
    (hCB : 1 + γ * ε < 1 + β * ε) (hBA : 1 + β * ε < 1 + α * ε)
    (hK : 1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC)) :
    0 ≥ α ∧ α > β ∧ β > γ ∧ γ > -1 / ε := by
  have htr := (curvature_triaxial_iff hA hB hC hCB hBA).mp hK
  have hα0 : α ≤ 0 := by nlinarith
  have hβα : β < α := by nlinarith
  have hγβ : γ < β := by nlinarith
  have hγ_inv : -1 / ε < γ := (div_lt_iff₀ hε).mpr (by linarith)
  exact ⟨hα0, hβα, hγβ, hγ_inv⟩

/-- Sharp curvature equivalence for perturbed biaxial ellipsoids of type `E_{A,B,B}(ε)`:
for `ε > 0`, `1 + β ε < 1 + α ε` and `K_{min} ≥ 1` holds iff `0 ≥ α ∧ α > β ∧ ε < -1 / β`. -/
theorem curvature_perturbed_abb_iff_sharp {α β ε : ℝ} (hε : 0 < ε) :
    (∃ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε),
        1 + β * ε < 1 + α * ε ∧
          1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hB)) ↔
      (0 ≥ α ∧ α > β ∧ ε < -1 / β) := by
  constructor
  · rintro ⟨hA, hB, hBA, hK⟩
    have habb := (curvature_biaxial_type_abb_iff hA hB hBA).2.mp hK
    have hα0 : α ≤ 0 := by nlinarith
    have hβα : β < α := by nlinarith
    have hβ0 : β < 0 := hβα.trans_le hα0
    have hε_lt : ε < -1 / β := by
      rw [lt_div_iff_of_neg hβ0]
      linarith
    exact ⟨hα0, hβα, hε_lt⟩
  · rintro ⟨hα0, hβα, hε_lt⟩
    have hβ0 : β < 0 := hβα.trans_le hα0
    have hB : 0 < 1 + β * ε := by
      have h1 : β * ε > -1 := by
        have hlt := (lt_div_iff_of_neg hβ0).mp hε_lt
        linarith
      linarith
    have hBA : 1 + β * ε < 1 + α * ε := by nlinarith
    have hA : 0 < 1 + α * ε := hB.trans hBA
    have hA1 : 1 + α * ε ≤ 1 := by nlinarith
    refine ⟨hA, hB, hBA, ?_⟩
    exact (curvature_biaxial_type_abb_iff hA hB hBA).2.mpr hA1

/-- **Counterexample to the perturbed biaxial curvature lower bound `α / β < ε`**:
at `(α, β, ε) = (-1, -2, 1 / 10)`, `E_{1+αε, 1+βε, 1+βε}` satisfies `0 > α > β`, `A > B > 0`,
and `K_{min} = 100 / 81 ≥ 1`, yet `ε = 1 / 10 < 1 / 2 = α / β`, refuting `α / β < ε`. -/
theorem counterexample_bi1 :
    let α : ℝ := -1
    let β : ℝ := -2
    let ε : ℝ := 1 / 10
    have hA : 0 < 1 + α * ε := by norm_num [α, ε]
    have hB : 0 < 1 + β * ε := by norm_num [β, ε]
    0 > α ∧ α > β ∧ 1 + β * ε < 1 + α * ε ∧
      1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hB) ∧ ¬(α / β < ε) := by
  intro α β ε hA hB
  refine ⟨by norm_num [α], by norm_num [α, β], by norm_num [α, β, ε], ?_, by norm_num [α, β, ε]⟩
  exact (curvature_biaxial_type_abb_iff hA hB (by norm_num [α, β, ε])).2.mpr (by norm_num [α, ε])

/-- Perturbed biaxial `E_{A,A,B}(ε)` curvature equivalence: for `ε > 0`,
`1 + β ε < 1 + α ε` and `K_{min}(E_{1+αε, 1+αε, 1+βε}) ≥ 1` holds iff
`α < 0 ∧ 2 * α < β ∧ β < α ∧ ε ≤ (β - 2 * α) / α²`. -/
theorem curvature_perturbed_aab_iff {α β ε : ℝ} (hε : 0 < ε) :
    (∃ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε),
        1 + β * ε < 1 + α * ε ∧
          1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hA hB)) ↔
      (α < 0 ∧ 2 * α < β ∧ β < α ∧ ε ≤ (β - 2 * α) / α ^ 2) := by
  constructor
  · rintro ⟨hA, hB, hBA, hK⟩
    obtain ⟨hA1, hsq⟩ := (curvature_biaxial_type_aab_iff hA hB hBA).2.mp hK
    have hβα : β < α := by nlinarith
    have hα0 : α < 0 := by
      by_contra hnot
      have hge : 0 ≤ α := not_lt.mp hnot
      have hA_eq : 1 + α * ε = 1 := by nlinarith
      linarith [show (1 : ℝ) ≤ 1 + β * ε by rw [hA_eq] at hsq; linarith]
    have hquad : α ^ 2 * ε ≤ β - 2 * α := by
      have hexp : 1 + 2 * α * ε + α ^ 2 * ε ^ 2 ≤ 1 + β * ε := by nlinarith
      have hfac : ε * (α ^ 2 * ε - (β - 2 * α)) ≤ 0 := by linarith
      have hle : α ^ 2 * ε - (β - 2 * α) ≤ 0 :=
        nonpos_of_mul_nonpos_right hfac hε
      linarith
    have hε_le : ε ≤ (β - 2 * α) / α ^ 2 :=
      (le_div_iff₀ (sq_pos_of_ne_zero hα0.ne)).mpr (by linarith)
    have h2αβ : 2 * α < β := by
      have : 0 < α ^ 2 * ε := mul_pos (sq_pos_of_ne_zero hα0.ne) hε
      linarith
    exact ⟨hα0, h2αβ, hβα, hε_le⟩
  · rintro ⟨hα0, h2αβ, hβα, hε_le⟩
    have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα0.ne
    have hquad : α ^ 2 * ε ≤ β - 2 * α := by
      have := (le_div_iff₀ hα2).mp hε_le
      linarith
    have hlt_inv : (β - 2 * α) / α ^ 2 < -1 / α := by
      have hneg_eq : (-1 : ℝ) / α = (-α) / α ^ 2 := by field_simp [hα0.ne]
      rw [hneg_eq]
      exact div_lt_div_of_pos_right (by linarith) hα2
    have hA : 0 < 1 + α * ε := by
      have hε_inv : ε < -1 / α := hε_le.trans_lt hlt_inv
      have h1 : α * ε > -1 := by
        have hlt := (lt_div_iff_of_neg hα0).mp hε_inv
        linarith
      linarith
    have hsq : (1 + α * ε) ^ 2 ≤ 1 + β * ε := by
      have hfac : 0 ≤ ε * ((β - 2 * α) - α ^ 2 * ε) := mul_nonneg hε.le (by linarith)
      linarith
    have hB : 0 < 1 + β * ε := (sq_pos_of_pos hA).trans_le hsq
    have hBA : 1 + β * ε < 1 + α * ε := by nlinarith
    have hA1 : 1 + α * ε ≤ 1 := by nlinarith
    refine ⟨hA, hB, hBA, ?_⟩
    exact (curvature_biaxial_type_aab_iff hA hB hBA).2.mpr ⟨hA1, hsq⟩

/-- Exact minimum Gaussian curvature `K_{min}(ε) = (1 + γ ε)² / ((1 + α ε)² (1 + β ε)²)` for
perturbed triaxial ellipsoids (`γ ≤ β ≤ α`, `ε > 0`). -/
theorem minGaussianCurvature_perturbed_triaxial_eq {α β γ ε : ℝ} (hε : 0 < ε)
    (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε)
    (hγβ : γ ≤ β) (hβα : β ≤ α) :
    minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) =
      (1 + γ * ε) ^ 2 / ((1 + α * ε) ^ 2 * (1 + β * ε) ^ 2) :=
  minGaussianCurvature_ellipsoid hA hB hC (by nlinarith) (by nlinarith)

/-- **Counterexample to the triaxial denominator `(1 + β ε)² (1 + γ ε)²` in `K_{min}(ε)`**:
at `(α, β, γ, ε) = (-1, -2, -3, 1 / 10)`, `K_{min}(E_{1+αε, 1+βε, 1+γε}) = 4900 / 5184` differs
from the expression `(1 + γ ε)² / ((1 + β ε)² (1 + γ ε)²) = 100 / 64`. -/
theorem counterexample_triaxial_kmin_formula :
    let α : ℝ := -1
    let β : ℝ := -2
    let γ : ℝ := -3
    let ε : ℝ := 1 / 10
    have hA : 0 < 1 + α * ε := by norm_num [α, ε]
    have hB : 0 < 1 + β * ε := by norm_num [β, ε]
    have hC : 0 < 1 + γ * ε := by norm_num [γ, ε]
    minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC) ≠
      (1 + γ * ε) ^ 2 / ((1 + β * ε) ^ 2 * (1 + γ * ε) ^ 2) := by
  intro α β γ ε hA hB hC
  rw [minGaussianCurvature_perturbed_triaxial_eq (by norm_num [ε]) hA hB hC
    (by norm_num [γ, β]) (by norm_num [β, α])]
  norm_num [α, β, γ, ε]

/-- Perturbed triaxial curvature equivalence: for `ε > 0`,
`1 + γ ε < 1 + β ε < 1 + α ε` and `K_{min}(E_{1+αε, 1+βε, 1+γε}) ≥ 1` holds iff
`0 > α ∧ α > β ∧ β > γ ∧ γ > α + β ∧ ε ≤ (γ - α - β) / (α * β)`. -/
theorem curvature_perturbed_triaxial_iff {α β γ ε : ℝ} (hε : 0 < ε) :
    (∃ (hA : 0 < 1 + α * ε) (hB : 0 < 1 + β * ε) (hC : 0 < 1 + γ * ε),
        1 + γ * ε < 1 + β * ε ∧ 1 + β * ε < 1 + α * ε ∧
          1 ≤ minGaussianCurvature (𝓡 2) (Ellipsoid hA hB hC)) ↔
      (0 > α ∧ α > β ∧ β > γ ∧ γ > α + β ∧ ε ≤ (γ - α - β) / (α * β)) := by
  constructor
  · rintro ⟨hA, hB, hC, hCB, hBA, hK⟩
    obtain ⟨hA1, hAB⟩ := (curvature_triaxial_iff hA hB hC hCB hBA).mp hK
    have hγβ : γ < β := by nlinarith
    have hβα : β < α := by nlinarith
    have hα0 : α < 0 := by
      by_contra hnot
      have hge : 0 ≤ α := not_lt.mp hnot
      have hA_eq : 1 + α * ε = 1 := by nlinarith
      rw [hA_eq, one_mul] at hAB
      linarith
    have hβ0 : β < 0 := hβα.trans hα0
    have hαβ_pos : 0 < α * β := mul_pos_of_neg_of_neg hα0 hβ0
    have hquad : α * β * ε ≤ γ - α - β := by
      have hexp : 1 + (α + β) * ε + α * β * ε ^ 2 ≤ 1 + γ * ε := by nlinarith
      have hfac : ε * (α * β * ε - (γ - α - β)) ≤ 0 := by linarith
      have hle : α * β * ε - (γ - α - β) ≤ 0 := nonpos_of_mul_nonpos_right hfac hε
      linarith
    have hγ_gt : α + β < γ := by nlinarith [mul_pos hαβ_pos hε]
    have hε_le : ε ≤ (γ - α - β) / (α * β) := (le_div_iff₀ hαβ_pos).mpr (by linarith)
    exact ⟨hα0, hβα, hγβ, hγ_gt, hε_le⟩
  · rintro ⟨hα0, hβα, hγβ, hγ_gt, hε_le⟩
    have hβ0 : β < 0 := hβα.trans hα0
    have hγ0 : γ < 0 := hγβ.trans hβ0
    have hαβ_pos : 0 < α * β := mul_pos_of_neg_of_neg hα0 hβ0
    have hquad : α * β * ε ≤ γ - α - β := by
      have := (le_div_iff₀ hαβ_pos).mp hε_le
      linarith
    have hC : 0 < 1 + γ * ε := by
      have hγ_le : γ * ((γ - α - β) / (α * β)) ≤ γ * ε :=
        mul_le_mul_of_nonpos_left hε_le hγ0.le
      have hnum : 0 < α * β + γ * (γ - α - β) := by
        have hid : α * β + γ * (γ - α - β) = (α - γ) * (β - γ) := by ring
        rw [hid]
        exact mul_pos (by linarith) (by linarith)
      have hfrac : 0 < 1 + γ * ((γ - α - β) / (α * β)) := by
        have hsub : 1 + γ * ((γ - α - β) / (α * β)) =
            (α * β + γ * (γ - α - β)) / (α * β) := by
          rw [← mul_div_assoc, one_add_div hαβ_pos.ne']
        rw [hsub]
        exact div_pos hnum hαβ_pos
      linarith
    have hCB : 1 + γ * ε < 1 + β * ε := by nlinarith
    have hBA : 1 + β * ε < 1 + α * ε := by nlinarith
    have hB : 0 < 1 + β * ε := hC.trans hCB
    have hA : 0 < 1 + α * ε := hB.trans hBA
    have hA1 : 1 + α * ε ≤ 1 := by nlinarith
    have hAB : (1 + α * ε) * (1 + β * ε) ≤ 1 + γ * ε := by
      have hfac : 0 ≤ ε * ((γ - α - β) - α * β * ε) := mul_nonneg hε.le (by linarith)
      linarith
    refine ⟨hA, hB, hC, hCB, hBA, ?_⟩
    exact (curvature_triaxial_iff hA hB hC hCB hBA).mpr ⟨hA1, hAB⟩

end PerturbedCurvatureConditions

end Papers.arxiv_2201_07015
