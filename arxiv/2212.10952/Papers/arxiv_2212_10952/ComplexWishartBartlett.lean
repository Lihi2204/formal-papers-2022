module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Alexandrov, "On W-operators and
   superintegrability for dessins d'enfant", arXiv:2212.10952 (v1),
   https://arxiv.org/abs/2212.10952, DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ComplexWishart.Basic
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2212_10952.HermitianConeMeasure

import PaperLib.Probability.RandomMatrix.ComplexWishartInverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Laguerre Hermitian Cone Measure and Complex Bartlett–Wishart Equivalence

Connects the positive-definite Hermitian matrix-model measure
`laguerreConeMeasure N M lamDiag` weighted by `(det Φ)^{N-M} exp(-Tr(Λ Φ))`
(`Λ = diag(λ₁, ..., λ_M)`, `λ_i > 0`, `M ≤ N`) to the scaled complex Wishart Gram law
`C * (Zᴴ * Z) * Cᴴ` under `Z ~ stdComplexGaussianMatrix N M` (`C = diag(λ_i^{-1/2})`):

1. **Scaled cone-to-Bartlett measure identity (`laguerreConeMeasure_eq_smul_map_bartlett`)**:
   via the Cholesky change of variables `HermitianConeMeasure.map_cholesky_hermitianLebesgue`,
   the 1-D change of variables `u = λ_i r²`, and `properComplexGaussianPDFReal`, identifies
   `laguerreConeMeasure N M lamDiag` as
   `Γ_M^ℂ(N) · (∏ i, λ_i)^{-N}` times the pushforward of `bartlettCoordMeasure N M`.
2. **Inductive complex Bartlett theorem (`map_conjTranspose_mul_stdComplexGaussianMatrix`)**:
   for `M ≤ N`, proves by induction on `M` via Gram–Schmidt orthogonal complement isometries that
   `Zᴴ * Z` under `stdComplexGaussianMatrix N M` equals the pushforward of
   `bartlettCoordMeasure N M` under `hermTriGram M`.
3. **Cone-to-Wishart measure identity (`map_val_laguerreConeMeasure_eq_smul_map_wishart`)**:
   combines (1) and (2) into a single exact measure equality on `Matrix (Fin M) (Fin M) ℂ`,
   yielding both cone integrability and exact Wishart reduction for Eqs. (19)–(20) of `MM.tex`.

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Section 3: Eqs. (19)–(20)
(Ambjørn–Chekhov positive-definite Hermitian matrix model).

## Formalization Notes

See `README.md#formalization-notes`, Erratum 2 (the normalization `Γ_M^ℂ(N) (det Λ)^{-N}` and
convergence condition `M ≤ N` are enforced here; counterexamples for sign and `N < M` live in
`LaguerreMatrixModel.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open Finset MeasureTheory Matrix ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix

/-! ### 1. Bartlett coordinate law and Laguerre cone measure -/

section Definitions

/-- Independent Bartlett diagonal coordinate law `∏_{i < M} √(Gamma(N - i, 1))` on
`Fin M → ℝ`. -/
def bartlettDiagCoord (N M : ℕ) : Measure (Fin M → ℝ) :=
  Measure.pi fun i : Fin M ↦
    (gammaMeasure ((N - (i : ℕ) : ℕ) : ℝ) 1).map Real.sqrt

theorem bartlettDiagCoord_def (N M : ℕ) :
    bartlettDiagCoord N M =
      Measure.pi fun i : Fin M ↦
        (gammaMeasure ((N - (i : ℕ) : ℕ) : ℝ) 1).map Real.sqrt := by rfl

/-- Bartlett Cholesky coordinate measure on `HermTriCoord M`: independent diagonal
`√(Gamma(N - i, 1))` entries paired with i.i.d. `CN(0, 1)` strictly lower-triangular entries. -/
def bartlettCoordMeasure (N M : ℕ) : Measure (HermTriCoord M) :=
  (bartlettDiagCoord N M).prod (properComplexGaussianMeasure (0 : StrictLowerIdx M → ℂ) 1)

theorem bartlettCoordMeasure_def (N M : ℕ) :
    bartlettCoordMeasure N M =
      (bartlettDiagCoord N M).prod
        (properComplexGaussianMeasure (0 : StrictLowerIdx M → ℂ) 1) := by rfl

lemma isProbabilityMeasure_bartlettDiagCoord {N M : ℕ} (hMN : M ≤ N) :
    IsProbabilityMeasure (bartlettDiagCoord N M) := by
  have hprob : ∀ i : Fin M,
      IsProbabilityMeasure ((gammaMeasure ((N - (i : ℕ) : ℕ) : ℝ) 1).map Real.sqrt) :=
    fun i ↦ by
      have hi : 0 < ((N - (i : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < N - (i : ℕ))
      have := isProbabilityMeasure_gammaMeasure hi one_pos
      exact inferInstance
  exact Measure.pi.instIsProbabilityMeasure _

lemma isProbabilityMeasure_bartlettCoordMeasure {N M : ℕ} (hMN : M ≤ N) :
    IsProbabilityMeasure (bartlettCoordMeasure N M) := by
  have := isProbabilityMeasure_bartlettDiagCoord hMN
  rw [bartlettCoordMeasure_def]
  infer_instance

lemma ae_mem_posDiagTriRegion_bartlettCoordMeasure {N M : ℕ} (hMN : M ≤ N) :
    ∀ᵐ x ∂bartlettCoordMeasure N M, x ∈ posDiagTriRegion M := by
  have (i : Fin M) :
      IsProbabilityMeasure ((gammaMeasure ((N - (i : ℕ) : ℕ) : ℝ) 1).map Real.sqrt) :=
    have hi : 0 < ((N - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - (i : ℕ))
    have := isProbabilityMeasure_gammaMeasure hi one_pos
    inferInstance
  have hdiag : ∀ᵐ v ∂bartlettDiagCoord N M, ∀ i : Fin M, 0 < v i := by
    rw [ae_iff, bartlettDiagCoord_def]
    have hcomp : {v : Fin M → ℝ | ¬ ∀ i : Fin M, 0 < v i} =
        ⋃ i : Fin M, (fun v : Fin M → ℝ ↦ v i) ⁻¹' {r : ℝ | ¬ 0 < r} := by
      ext v; simp
    rw [hcomp, measure_iUnion_null_iff]
    intro i
    have hi : 0 < ((N - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - (i : ℕ))
    have hmap : (Measure.pi fun j : Fin M ↦
        (gammaMeasure ((N - (j : ℕ) : ℕ) : ℝ) 1).map Real.sqrt).map
          (Function.eval i) =
        (gammaMeasure ((N - (i : ℕ) : ℕ) : ℝ) 1).map Real.sqrt :=
      (MeasureTheory.measurePreserving_eval _ i).map_eq
    have hs : MeasurableSet {r : ℝ | ¬ 0 < r} := measurableSet_Ioi.compl
    rw [← Measure.map_apply (measurable_pi_apply i) hs, hmap,
      Measure.map_apply Real.continuous_sqrt.measurable hs]
    have hae : ∀ᵐ u ∂gammaMeasure ((N - (i : ℕ) : ℕ) : ℝ) 1, 0 < u := ae_pos_gammaMeasure _ _
    refine measure_mono_null (fun u hu ↦ ?_) (ae_iff.mp hae)
    change ¬ 0 < Real.sqrt u at hu
    change ¬ 0 < u
    exact fun h ↦ hu (Real.sqrt_pos.mpr h)
  rw [bartlettCoordMeasure_def]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_posDiagTriRegion M)).mpr ?_
  filter_upwards [hdiag] with v hv
  exact ae_of_all _ fun _ ↦ mem_posDiagTriRegion.mpr hv

/-- Diagonal inverse-square-root scaling matrix `diag(λ_i^{-1/2})`. -/
def scaleDiagMatrix {M : ℕ} (lamDiag : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal fun i ↦ ((Real.sqrt (lamDiag i))⁻¹ : ℂ)

theorem scaleDiagMatrix_def {M : ℕ} (lamDiag : Fin M → ℝ) :
    scaleDiagMatrix lamDiag = Matrix.diagonal fun i ↦ ((Real.sqrt (lamDiag i))⁻¹ : ℂ) := by rfl

@[simp] theorem scaleDiagMatrix_conjTranspose {M : ℕ} (lamDiag : Fin M → ℝ) :
    (scaleDiagMatrix lamDiag)ᴴ = scaleDiagMatrix lamDiag := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [scaleDiagMatrix_def]
  · simp [scaleDiagMatrix_def, hij, Ne.symm hij]

theorem scaleDiagMatrix_conjTranspose_mul_self {M : ℕ} {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) :
    (scaleDiagMatrix lamDiag)ᴴ * scaleDiagMatrix lamDiag =
      (Matrix.diagonal fun i ↦ (lamDiag i : ℂ))⁻¹ := by
  rw [scaleDiagMatrix_conjTranspose, scaleDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  symm
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (hlam i).le, ← Complex.ofReal_mul, inv_mul_cancel₀ (hlam i).ne',
    Complex.ofReal_one]

/-- Laguerre cone measure on `HermitianMat M`, restricting `hermitianLebesgue M` to
`posDefHermitianSet M` with density `(det Φ)^{N-M} exp(-Tr(Λ Φ))` for
`Λ = diag(λ₁, ..., λ_M)`. -/
def laguerreConeMeasure (N M : ℕ) (lamDiag : Fin M → ℝ) : Measure (HermitianMat M) :=
  ((hermitianLebesgue M).restrict (posDefHermitianSet M)).withDensity
    fun Φ ↦ ENNReal.ofReal ((Φ.1.det.re) ^ ((N : ℤ) - (M : ℤ)) *
      Real.exp (-((Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) * Φ.1).trace.re))

theorem laguerreConeMeasure_def (N M : ℕ) (lamDiag : Fin M → ℝ) :
    laguerreConeMeasure N M lamDiag =
      ((hermitianLebesgue M).restrict (posDefHermitianSet M)).withDensity
        fun Φ ↦ ENNReal.ofReal ((Φ.1.det.re) ^ ((N : ℤ) - (M : ℤ)) *
          Real.exp (-((Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) * Φ.1).trace.re)) := by rfl

/-- Cholesky-coordinate diagonal scaling by `λ_i^{-1/2}` corresponding to `L ↦ Λ^{-1/2} L`. -/
def scaleHermTri {M : ℕ} (lamDiag : Fin M → ℝ) (x : HermTriCoord M) : HermTriCoord M :=
  (fun i ↦ (Real.sqrt (lamDiag i))⁻¹ * x.1 i,
    fun p ↦ ((Real.sqrt (lamDiag p.1.1))⁻¹ : ℂ) * x.2 p)

theorem scaleHermTri_def {M : ℕ} (lamDiag : Fin M → ℝ) (x : HermTriCoord M) :
    scaleHermTri lamDiag x = (fun i ↦ (Real.sqrt (lamDiag i))⁻¹ * x.1 i,
      fun p ↦ ((Real.sqrt (lamDiag p.1.1))⁻¹ : ℂ) * x.2 p) := by rfl

end Definitions

/-! ### 2. Scaled cone-to-Bartlett measure identity -/

section ConeToBartlett

@[local fun_prop] private lemma measurable_scaleHermTri {M : ℕ} (lamDiag : Fin M → ℝ) :
    Measurable (scaleHermTri lamDiag) := by
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun i ↦
      Measurable.const_mul ((measurable_pi_apply i).comp measurable_fst) _
  · exact Measurable.of_eval fun p ↦
      Measurable.const_mul ((measurable_pi_apply p).comp measurable_snd) _

private lemma hermTriMatrix_scaleHermTri {M : ℕ} (lamDiag : Fin M → ℝ) (x : HermTriCoord M) :
    hermTriMatrix M (scaleHermTri lamDiag x) = scaleDiagMatrix lamDiag * hermTriMatrix M x := by
  ext i j
  rw [scaleDiagMatrix_def, Matrix.diagonal_mul, hermTriMatrix_apply, hermTriMatrix_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij.ne, hij.not_gt]
  · simp [scaleHermTri_def, Complex.ofReal_mul]
  · simp [scaleHermTri_def, hji.ne', hji]

private lemma hermTriGram_scaleHermTri {M : ℕ} (lamDiag : Fin M → ℝ) (x : HermTriCoord M) :
    (hermTriGram M (scaleHermTri lamDiag x) : Matrix (Fin M) (Fin M) ℂ) =
      scaleDiagMatrix lamDiag * (hermTriGram M x).1 * (scaleDiagMatrix lamDiag)ᴴ := by
  rw [coe_hermTriGram, coe_hermTriGram, hermTriMatrix_scaleHermTri, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private lemma withDensity_Ioi_two_mul_pow_exp_eq_map_sqrt_gamma (k : ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r ↦ ENNReal.ofReal (2 * r ^ (2 * k + 1) * Real.exp (-lam * r ^ 2))) =
      ENNReal.ofReal (Real.Gamma ((k + 1 : ℕ) : ℝ) * lam ^ (-(k + 1 : ℤ))) •
        (((gammaMeasure ((k + 1 : ℕ) : ℝ) 1).map Real.sqrt).map
          (fun r ↦ (Real.sqrt lam)⁻¹ * r)) := by
  have ha : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hgam_pos : 0 < Real.Gamma ((k + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos ha
  have hcomp :
      (((gammaMeasure ((k + 1 : ℕ) : ℝ) 1).map Real.sqrt).map
          (fun r ↦ (Real.sqrt lam)⁻¹ * r)) =
        (gammaMeasure ((k + 1 : ℕ) : ℝ) 1).map (fun u ↦ Real.sqrt (u / lam)) := by
    rw [Measure.map_map (by fun_prop : Measurable fun r : ℝ ↦ (Real.sqrt lam)⁻¹ * r)
      Real.continuous_sqrt.measurable]
    congr 1
    ext u
    dsimp only [Function.comp_apply]
    by_cases hu : 0 ≤ u
    · rw [Real.sqrt_div hu, div_eq_inv_mul]
    · have hu' : u ≤ 0 := (not_le.mp hu).le
      have hdiv : u / lam ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu' hlam.le
      rw [Real.sqrt_eq_zero'.mpr hu', Real.sqrt_eq_zero'.mpr hdiv, mul_zero]
  rw [hcomp]
  ext s hs
  have hmeas_w : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (2 * r ^ (2 * k + 1) * Real.exp (-lam * r ^ 2))) := by
    fun_prop
  have hmeas_sub : Measurable (fun u : ℝ ↦ Real.sqrt (u / lam)) :=
    Real.continuous_sqrt.measurable.comp (measurable_id.div_const lam)
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs, smul_apply, smul_eq_mul,
    Measure.map_apply hmeas_sub hs,
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
    withDensity_apply _ (hmeas_sub hs), Measure.restrict_restrict (hmeas_sub hs)]
  have hf_img : (fun r : ℝ ↦ lam * r ^ 2) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩; positivity
    · intro hu
      refine ⟨Real.sqrt (u / lam), Real.sqrt_pos.mpr (div_pos hu hlam), ?_⟩
      rw [Real.sq_sqrt (div_pos hu hlam).le, mul_div_cancel₀ _ hlam.ne']
  have hf_inj : Set.InjOn (fun r : ℝ ↦ lam * r ^ 2) (Set.Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ h
    have hr1 : 0 < r₁ := hr₁
    have hr2 : 0 < r₂ := hr₂
    have hsq : r₁ ^ 2 = r₂ ^ 2 := mul_left_cancel₀ hlam.ne' h
    nlinarith
  have hf_deriv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ lam * x ^ 2) (2 * lam * r) (Set.Ioi 0) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ lam * x ^ 2) (lam * (2 * r)) r := by
      simpa [pow_one] using ((hasDerivAt_id r).pow 2).const_mul lam
    rw [show lam * (2 * r) = 2 * lam * r by ring] at h1
    exact h1.hasDerivWithinAt
  let g : ℝ → ℝ≥0∞ :=
    (((fun u : ℝ ↦ Real.sqrt (u / lam)) ⁻¹' s).indicator
      (fun u : ℝ ↦ ENNReal.ofReal (Real.Gamma ((k + 1 : ℕ) : ℝ) * lam ^ (-(k + 1 : ℤ))) *
        gammaPDF ((k + 1 : ℕ) : ℝ) 1 u))
  have hgam_eq :
      ENNReal.ofReal (Real.Gamma ((k + 1 : ℕ) : ℝ) * lam ^ (-(k + 1 : ℤ))) *
          ∫⁻ u in ((fun u : ℝ ↦ Real.sqrt (u / lam)) ⁻¹' s) ∩ Set.Ioi 0,
            gammaPDF ((k + 1 : ℕ) : ℝ) 1 u =
        ∫⁻ u in Set.Ioi (0 : ℝ), g u := by
    have hgam_meas : Measurable (gammaPDF ((k + 1 : ℕ) : ℝ) 1) :=
      ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
    rw [← Measure.restrict_restrict (hmeas_sub hs), ← lintegral_indicator (hmeas_sub hs),
      ← lintegral_const_mul _ (hgam_meas.indicator (hmeas_sub hs))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    by_cases hu : Real.sqrt (u / lam) ∈ s <;> simp [g, hu]
  conv_lhs => rw [← Measure.restrict_restrict hs, ← lintegral_indicator hs]
  conv_rhs =>
    rw [hgam_eq, ← hf_img,
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf_deriv hf_inj g]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hsqrt : Real.sqrt ((lam * r ^ 2) / lam) = r := by
    rw [mul_div_cancel_left₀ _ hlam.ne', Real.sqrt_sq hr.le]
  have habs : |2 * lam * r| = 2 * lam * r := abs_of_pos (by positivity)
  have hu_pos : 0 ≤ lam * r ^ 2 := by positivity
  rw [habs]
  by_cases hrs : r ∈ s
  · have hm : lam * r ^ 2 ∈ (fun u : ℝ ↦ Real.sqrt (u / lam)) ⁻¹' s := by
      simpa [Set.mem_preimage, hsqrt] using hrs
    simp only [Set.indicator_of_mem hrs, g, Set.indicator_of_mem hm,
      gammaPDF_of_nonneg hu_pos]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : (lam * r ^ 2) ^ (((k + 1 : ℕ) : ℝ) - 1) = lam ^ k * r ^ (2 * k) := by
      rw [show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring, Real.rpow_natCast, mul_pow,
        ← pow_mul, mul_comm 2 k]
    rw [one_rpow, one_div, one_mul, hpow]
    have hlam_pow : lam * lam ^ (-(k + 1 : ℤ)) * lam ^ k = 1 := by
      calc lam * lam ^ (-(k + 1 : ℤ)) * lam ^ k
          = lam ^ (1 : ℤ) * lam ^ (-(k + 1 : ℤ)) * lam ^ (k : ℤ) := by simp
        _ = lam ^ ((1 : ℤ) + -(k + 1 : ℤ) + (k : ℤ)) := by
            rw [← zpow_add₀ hlam.ne', ← zpow_add₀ hlam.ne']
        _ = 1 := by simp
    symm
    calc (2 * lam * r) * (Real.Gamma ((k + 1 : ℕ) : ℝ) * lam ^ (-(k + 1 : ℤ)) *
          ((Real.Gamma ((k + 1 : ℕ) : ℝ))⁻¹ * (lam ^ k * r ^ (2 * k)) *
            Real.exp (-(lam * r ^ 2))))
        = 2 * (r ^ (2 * k) * r) * Real.exp (-lam * r ^ 2) *
            (Real.Gamma ((k + 1 : ℕ) : ℝ) * (Real.Gamma ((k + 1 : ℕ) : ℝ))⁻¹) *
            (lam * lam ^ (-(k + 1 : ℤ)) * lam ^ k) := by
          rw [show -(lam * r ^ 2) = -lam * r ^ 2 by ring]; ring
      _ = 2 * r ^ (2 * k + 1) * Real.exp (-lam * r ^ 2) := by
            rw [← pow_succ, mul_inv_cancel₀ hgam_pos.ne', hlam_pow, mul_one, mul_one]
  · have hm : lam * r ^ 2 ∉ (fun u : ℝ ↦ Real.sqrt (u / lam)) ⁻¹' s := by
      simpa [Set.mem_preimage, hsqrt] using hrs
    simp [Set.indicator_of_notMem hrs, g, Set.indicator_of_notMem hm]

private lemma measure_pi_smul_eq {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (c : ι → ℝ≥0∞) (hc : ∀ i, c i ≠ ⊤)
    (μ : ∀ i, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)] :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i : ι, c i) • Measure.pi μ := by
  have hfin : ∀ i, IsFiniteMeasure (c i • μ i) := fun i ↦
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (hc i).lt_top (measure_lt_top _ _)⟩
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp_rw [smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

private lemma diag_withDensity_eq_bartlett {N M : ℕ} (hMN : M ≤ N) {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) :
    (volume.restrict (Set.pi Set.univ fun _ : Fin M ↦ Set.Ioi (0 : ℝ))).withDensity
        (fun v ↦ ENNReal.ofReal (2 ^ M *
          (∏ i : Fin M, v i ^ (2 * (N - 1 - (i : ℕ)) + 1)) *
          Real.exp (-∑ i : Fin M, lamDiag i * v i ^ 2))) =
      ENNReal.ofReal ((∏ i : Fin M, Real.Gamma ((N - (i : ℕ) : ℕ) : ℝ)) *
          (∏ i : Fin M, lamDiag i ^ (-(N - (i : ℕ) : ℤ)))) •
        ((bartlettDiagCoord N M).map (fun v i ↦ (Real.sqrt (lamDiag i))⁻¹ * v i)) := by
  let μ₀ : Fin M → Measure ℝ := fun i ↦
    ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun r ↦
      ENNReal.ofReal (2 * r ^ (2 * (N - 1 - (i : ℕ)) + 1) * Real.exp (-lamDiag i * r ^ 2)))
  let c : Fin M → ℝ := fun i ↦
    Real.Gamma ((N - (i : ℕ) : ℕ) : ℝ) * lamDiag i ^ (-(N - (i : ℕ) : ℤ))
  let ν : Fin M → Measure ℝ := fun i ↦
    ((gammaMeasure ((N - (i : ℕ) : ℕ) : ℝ) 1).map Real.sqrt).map
      (fun r ↦ (Real.sqrt (lamDiag i))⁻¹ * r)
  have h1d : ∀ i : Fin M, μ₀ i = ENNReal.ofReal (c i) • ν i := fun i ↦ by
    have hk : N - 1 - (i : ℕ) + 1 = N - (i : ℕ) := by omega
    have h := withDensity_Ioi_two_mul_pow_exp_eq_map_sqrt_gamma (N - 1 - (i : ℕ)) (hlam i)
    rw [hk] at h
    have hexp : -(↑(N - 1 - (i : ℕ)) + 1 : ℤ) = -(N - (i : ℕ) : ℤ) := by omega
    simpa only [μ₀, c, ν, hexp] using h
  have hc_pos : ∀ i : Fin M, 0 < c i := fun i ↦ by
    have hi : 0 < ((N - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - (i : ℕ))
    exact mul_pos (Real.Gamma_pos_of_pos hi) (zpow_pos (hlam i) _)
  have hν_prob (i : Fin M) : IsProbabilityMeasure (ν i) := by
    have hi : 0 < ((N - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - (i : ℕ))
    have hgp : IsProbabilityMeasure (gammaMeasure ((N - (i : ℕ) : ℕ) : ℝ) 1) :=
      isProbabilityMeasure_gammaMeasure hi one_pos
    have hsp : IsProbabilityMeasure ((gammaMeasure ((N - (i : ℕ) : ℕ) : ℝ) 1).map Real.sqrt) :=
      inferInstance
    exact inferInstance
  have hμ₀_fin (i : Fin M) : IsFiniteMeasure (μ₀ i) := by
    rw [h1d i]
    have := hν_prob i
    exact ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ Set.univ)⟩
  have hLHS_pi :
      (volume.restrict (Set.pi Set.univ fun _ : Fin M ↦ Set.Ioi (0 : ℝ))).withDensity
          (fun v ↦ ENNReal.ofReal (2 ^ M *
            (∏ i : Fin M, v i ^ (2 * (N - 1 - (i : ℕ)) + 1)) *
            Real.exp (-∑ i : Fin M, lamDiag i * v i ^ 2))) =
        Measure.pi μ₀ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hs_pi : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
    rw [withDensity_apply _ hs_pi, Measure.restrict_restrict hs_pi, ← Set.pi_inter_distrib]
    have heq_fn :
        (Set.pi Set.univ fun i ↦ s i ∩ Set.Ioi (0 : ℝ)).indicator
          (fun v ↦ ENNReal.ofReal (2 ^ M *
            (∏ i : Fin M, v i ^ (2 * (N - 1 - (i : ℕ)) + 1)) *
            Real.exp (-∑ i : Fin M, lamDiag i * v i ^ 2))) =
          fun v ↦ ∏ i : Fin M, (s i ∩ Set.Ioi (0 : ℝ)).indicator (fun r ↦
            ENNReal.ofReal (2 * r ^ (2 * (N - 1 - (i : ℕ)) + 1) *
              Real.exp (-lamDiag i * r ^ 2))) (v i) := by
      ext v
      by_cases hv : v ∈ Set.pi Set.univ fun i ↦ s i ∩ Set.Ioi (0 : ℝ)
      · simp only [Set.mem_univ_pi] at hv
        rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr hv)]
        have hind : ∀ i : Fin M, (s i ∩ Set.Ioi (0 : ℝ)).indicator
            (fun r ↦ ENNReal.ofReal (2 * r ^ (2 * (N - 1 - (i : ℕ)) + 1) *
              Real.exp (-lamDiag i * r ^ 2))) (v i) =
            ENNReal.ofReal (2 * v i ^ (2 * (N - 1 - (i : ℕ)) + 1) *
              Real.exp (-lamDiag i * v i ^ 2)) := fun i ↦
          Set.indicator_of_mem (hv i) _
        simp_rw [hind]
        have hnn : ∀ i ∈ (Finset.univ : Finset (Fin M)),
            0 ≤ 2 * v i ^ (2 * (N - 1 - (i : ℕ)) + 1) * Real.exp (-lamDiag i * v i ^ 2) :=
          fun i _ ↦ by have hvi : 0 < v i := (hv i).2; positivity
        rw [← ENNReal.ofReal_prod_of_nonneg hnn]
        congr 1
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, Finset.sum_neg_distrib, neg_mul]
      · rw [Set.indicator_of_notMem hv]
        simp only [Set.mem_univ_pi, not_forall] at hv
        obtain ⟨i₀, hi₀⟩ := hv
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
          (Set.indicator_of_notMem hi₀ _)).symm
    rw [← lintegral_indicator (MeasurableSet.univ_pi fun i ↦ (hs i).inter measurableSet_Ioi),
      heq_fn, volume_pi, TauCeti.lintegral_fintype_prod_eq_prod]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [μ₀]
      rw [withDensity_apply _ (hs i), Measure.restrict_restrict (hs i),
        ← lintegral_indicator ((hs i).inter measurableSet_Ioi)]
    · exact fun i ↦ ((by fun_prop : Measurable fun r : ℝ ↦
        ENNReal.ofReal (2 * r ^ (2 * (N - 1 - (i : ℕ)) + 1) *
          Real.exp (-lamDiag i * r ^ 2))).indicator ((hs i).inter measurableSet_Ioi))
  have hpi_map :
      (bartlettDiagCoord N M).map (fun v i ↦ (Real.sqrt (lamDiag i))⁻¹ * v i) =
        Measure.pi ν := by
    have := isProbabilityMeasure_bartlettDiagCoord hMN
    rw [bartlettDiagCoord_def,
      Measure.pi_map_pi (f := fun i r ↦ (Real.sqrt (lamDiag i))⁻¹ * r) fun i ↦
        (measurable_const.mul measurable_id).aemeasurable]
  rw [hLHS_pi, hpi_map, show Measure.pi μ₀ = Measure.pi (fun i ↦ ENNReal.ofReal (c i) • ν i) from
      congrArg Measure.pi (funext h1d),
    @measure_pi_smul_eq _ _ _ _ (fun i ↦ ENNReal.ofReal (c i)) (fun _ ↦ ENNReal.ofReal_ne_top) ν
      (fun i ↦ let _ := hν_prob i; inferInstance),
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (hc_pos i).le)]
  congr 2
  simp only [c, Finset.prod_mul_distrib]

private lemma offDiag_withDensity_eq_properComplexGaussian {M : ℕ} {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) :
    (volume : Measure (StrictLowerIdx M → ℂ)).withDensity
        (fun w ↦ ENNReal.ofReal (Real.exp (-∑ p : StrictLowerIdx M, lamDiag p.1.1 * ‖w p‖ ^ 2))) =
      ENNReal.ofReal (Real.pi ^ (M * (M - 1) / 2) *
          (∏ i : Fin M, lamDiag i ^ (-(i : ℤ)))) •
        ((properComplexGaussianMeasure (0 : StrictLowerIdx M → ℂ) 1).map
          (fun w p ↦ ((Real.sqrt (lamDiag p.1.1))⁻¹ : ℂ) * w p)) := by
  let C : Matrix (StrictLowerIdx M) (StrictLowerIdx M) ℂ :=
    Matrix.diagonal fun p : StrictLowerIdx M ↦ ((lamDiag p.1.1)⁻¹ : ℂ)
  let Cs : Matrix (StrictLowerIdx M) (StrictLowerIdx M) ℂ :=
    Matrix.diagonal fun p : StrictLowerIdx M ↦ ((Real.sqrt (lamDiag p.1.1))⁻¹ : ℂ)
  have hC_pos : C.PosDef := Matrix.PosDef.diagonal fun p ↦ by
    rw [← Complex.ofReal_inv, Complex.pos_iff]
    exact ⟨inv_pos.mpr (hlam p.1.1), rfl⟩
  have hCs_mul : Cs * (1 : Matrix (StrictLowerIdx M) (StrictLowerIdx M) ℂ) * Csᴴ = C := by
    rw [Matrix.mul_one]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Cs, C, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_apply_eq, Pi.star_apply, Complex.star_def, map_inv₀, Complex.conj_ofReal,
        ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam p.1.1).le]
    · simp [Cs, C, hpq]
  have hmap_aff :
      (properComplexGaussianMeasure (0 : StrictLowerIdx M → ℂ) 1).map
          (fun w p ↦ ((Real.sqrt (lamDiag p.1.1))⁻¹ : ℂ) * w p) =
        properComplexGaussianMeasure (0 : StrictLowerIdx M → ℂ) C := by
    have hfun : (fun w : StrictLowerIdx M → ℂ ↦ fun p ↦ ((Real.sqrt (lamDiag p.1.1))⁻¹ : ℂ) * w p) =
        fun w ↦ Cs *ᵥ w + 0 := by
      ext w p
      simp [Cs, Matrix.mulVec_diagonal]
    rw [hfun, map_affine_properComplexGaussianMeasure (0 : StrictLowerIdx M → ℂ)
      Matrix.PosDef.one.posSemidef Cs 0, Matrix.mulVec_zero, add_zero, hCs_mul]
  rw [hmap_aff, properComplexGaussianMeasure_eq_withDensity _ hC_pos]
  have hdetC : C.det.re = ∏ p : StrictLowerIdx M, (lamDiag p.1.1)⁻¹ := by
    rw [Matrix.det_diagonal]
    simp_rw [← Complex.ofReal_inv]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have hprod_idx : (∏ p : StrictLowerIdx M, (lamDiag p.1.1)⁻¹) =
      ∏ i : Fin M, lamDiag i ^ (-(i : ℤ)) := by
    rw [← Finset.prod_subtype (Finset.univ.filter fun q : Fin M × Fin M ↦ q.2 < q.1)
      (fun _ ↦ by simp) fun q ↦ (lamDiag q.1)⁻¹, Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hfilt : (Finset.univ.filter fun j : Fin M ↦ j < i) = Finset.Iio i := by ext j; simp
    have hc : ∀ j : Fin M, (lamDiag (i, j).1)⁻¹ = (lamDiag i)⁻¹ := fun _ ↦ rfl
    rw [← Finset.prod_filter, hfilt, Finset.prod_congr rfl fun j _ ↦ hc j, Finset.prod_const,
      Fin.card_Iio, _root_.zpow_neg, zpow_natCast, inv_pow]
  have hCinv : C⁻¹ = Matrix.diagonal fun p : StrictLowerIdx M ↦ (lamDiag p.1.1 : ℂ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext p
    simp [(hlam p.1.1).ne']
  have hquad : ∀ w : StrictLowerIdx M → ℂ,
      (star (w - 0) ⬝ᵥ C⁻¹ *ᵥ (w - 0)).re =
        ∑ p : StrictLowerIdx M, lamDiag p.1.1 * ‖w p‖ ^ 2 := fun w ↦ by
    rw [sub_zero, hCinv]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← mul_assoc, Complex.star_def, mul_comm ((starRingEnd ℂ) (w p)), mul_assoc,
      mul_comm ((starRingEnd ℂ) (w p)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  have hconst : Real.pi ^ Fintype.card (StrictLowerIdx M) * C.det.re =
      Real.pi ^ (M * (M - 1) / 2) * (∏ i : Fin M, lamDiag i ^ (-(i : ℤ))) := by
    rw [strictLowerIdx_card M, hdetC, hprod_idx]
  have hconst_pos : 0 < Real.pi ^ (M * (M - 1) / 2) * (∏ i : Fin M, lamDiag i ^ (-(i : ℤ))) :=
    mul_pos (pow_pos Real.pi_pos _) (Finset.prod_pos fun i _ ↦ zpow_pos (hlam i) _)
  rw [← withDensity_smul _ (measurable_properComplexGaussianPDF _ _)]
  congr 1
  ext w
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [properComplexGaussianPDF_eq_ofReal]
  dsimp only
  rw [properComplexGaussianPDFReal_of_posDef _ _ hC_pos,
    hquad, hconst, ← ENNReal.ofReal_mul hconst_pos.le, mul_div_cancel₀ _ hconst_pos.ne']

private lemma map_withDensity_of_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {d : β → ℝ≥0∞} (hd : Measurable d) :
    (μ.map f).withDensity d = (μ.withDensity (d ∘ f)).map f := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_map (hd.indicator hs) hf, Measure.map_apply hf hs,
    withDensity_apply _ (hf hs), ← lintegral_indicator (hf hs)]
  congr 1

/-- **Scaled Laguerre cone-to-Bartlett measure identity**: for `M ≤ N` and `0 < lamDiag i`,
`laguerreConeMeasure N M lamDiag` equals `Γ_M^ℂ(N) · (∏ i, λ_i)^{-N}` times the pushforward of
`bartlettCoordMeasure N M` under `x ↦ hermTriGram M (scaleHermTri lamDiag x)`. -/
theorem laguerreConeMeasure_eq_smul_map_bartlett {N M : ℕ} (hMN : M ≤ N)
    {lamDiag : Fin M → ℝ} (hlam : ∀ i : Fin M, 0 < lamDiag i) :
    laguerreConeMeasure N M lamDiag =
      ENNReal.ofReal (complexMultivariateGamma M (N : ℝ) *
          (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ))) •
        ((bartlettCoordMeasure N M).map fun x ↦ hermTriGram M (scaleHermTri lamDiag x)) := by
  let dens : HermitianMat M → ℝ≥0∞ := fun Φ ↦ ENNReal.ofReal
    ((Φ.1.det.re) ^ ((N : ℤ) - (M : ℤ)) *
      Real.exp (-((Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) * Φ.1).trace.re))
  let : BorelSpace (HermitianMat M) := Subtype.borelSpace _
  have hzpow : ∀ z : ℤ, Measurable fun r : ℝ ↦ r ^ z := fun z ↦ by
    cases z with
    | ofNat n => simpa using (measurable_id : Measurable fun r : ℝ ↦ r).pow_const n
    | negSucc n =>
      rw [show (fun r : ℝ ↦ r ^ Int.negSucc n) = fun r ↦ (r ^ (n + 1))⁻¹ from
        funext fun r ↦ zpow_negSucc r n]
      exact ((measurable_id : Measurable fun r : ℝ ↦ r).pow_const (n + 1)).inv
  have hdens_meas : Measurable dens := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hdet : Measurable fun Φ : HermitianMat M ↦ (Φ.1.det.re) ^ ((N : ℤ) - (M : ℤ)) :=
      (hzpow ((N : ℤ) - (M : ℤ))).comp
        (Complex.continuous_re.comp continuous_subtype_val.matrix_det).measurable
    have htr : Measurable fun Φ : HermitianMat M ↦
        Real.exp (-((Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) * Φ.1).trace.re) :=
      Real.continuous_exp.measurable.comp <| Continuous.measurable <| Continuous.neg <|
        Complex.continuous_re.comp <| continuous_id.matrix_trace.comp <|
          continuous_const.matrix_mul continuous_subtype_val
    exact hdet.mul htr
  have hwd : ((volume.restrict (posDiagTriRegion M)).withDensity
      (hermCholeskyJacobianDensity M)).withDensity (dens ∘ hermTriGram M) =
      (volume.restrict (posDiagTriRegion M)).withDensity
        (fun x ↦ hermCholeskyJacobianDensity M x * dens (hermTriGram M x)) :=
    (withDensity_mul _ (measurable_hermCholeskyJacobianDensity M)
      (hdens_meas.comp (measurable_hermTriGram M))).symm
  have hprod_cone :
      (volume.restrict (posDiagTriRegion M)).withDensity
          (fun x ↦ hermCholeskyJacobianDensity M x * dens (hermTriGram M x)) =
        ENNReal.ofReal (complexMultivariateGamma M (N : ℝ) *
            (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ))) •
          ((bartlettCoordMeasure N M).map (scaleHermTri lamDiag)) := by
    have hreg : posDiagTriRegion M =
        (Set.pi Set.univ fun _ : Fin M ↦ Set.Ioi (0 : ℝ)) ×ˢ
          (Set.univ : Set (StrictLowerIdx M → ℂ)) := by
      ext x; simp [mem_posDiagTriRegion]
    have hvol : (volume : Measure (HermTriCoord M)).restrict (posDiagTriRegion M) =
        (volume.restrict (Set.pi Set.univ fun _ : Fin M ↦ Set.Ioi (0 : ℝ))).prod
          (volume : Measure (StrictLowerIdx M → ℂ)) := by
      rw [hreg, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
    let d1 : (Fin M → ℝ) → ℝ≥0∞ := fun v ↦ ENNReal.ofReal
      (2 ^ M * (∏ i : Fin M, v i ^ (2 * (N - 1 - (i : ℕ)) + 1)) *
        Real.exp (-∑ i : Fin M, lamDiag i * v i ^ 2))
    let d2 : (StrictLowerIdx M → ℂ) → ℝ≥0∞ := fun w ↦
      ENNReal.ofReal (Real.exp (-∑ p : StrictLowerIdx M, lamDiag p.1.1 * ‖w p‖ ^ 2))
    have hd_prod :
        ((volume.restrict (Set.pi Set.univ fun _ : Fin M ↦ Set.Ioi (0 : ℝ))).prod
            (volume : Measure (StrictLowerIdx M → ℂ))).withDensity
            (fun x ↦ hermCholeskyJacobianDensity M x * dens (hermTriGram M x)) =
          ((volume.restrict (Set.pi Set.univ fun _ : Fin M ↦ Set.Ioi (0 : ℝ))).withDensity d1).prod
            ((volume : Measure (StrictLowerIdx M → ℂ)).withDensity d2) := by
      have h_eq_ae :
          (fun x : HermTriCoord M ↦ hermCholeskyJacobianDensity M x * dens (hermTriGram M x))
            =ᵐ[(volume.restrict (Set.pi Set.univ fun _ : Fin M ↦ Set.Ioi (0 : ℝ))).prod
              (volume : Measure (StrictLowerIdx M → ℂ))]
            fun x ↦ d1 x.1 * d2 x.2 := by
        rw [← hvol]
        filter_upwards [ae_restrict_mem (measurableSet_posDiagTriRegion M)] with ⟨v, w⟩ hv
        rw [mem_posDiagTriRegion] at hv
        have hv_pos : ∀ i : Fin M, 0 < v i := hv
        rw [hermCholeskyJacobianDensity_def]
        dsimp only [dens, d1, d2]
        rw [re_det_hermTriGram, trace_diagonal_mul_hermTriGram, neg_add, Real.exp_add]
        have hpow_eq : (∏ i : Fin M, v i ^ 2) ^ ((N : ℤ) - (M : ℤ)) =
            ∏ i : Fin M, v i ^ (2 * (N - M)) := by
          rw [show ((N : ℤ) - (M : ℤ)) = ((N - M : ℕ) : ℤ) by omega, zpow_natCast,
            ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul]
        rw [hpow_eq]
        have hnn1 : 0 ≤ 2 ^ M * ∏ i : Fin M, v i ^ (2 * (M - 1 - (i : ℕ)) + 1) :=
          mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hv_pos i).le _)
        have hnn2 : 0 ≤ (∏ i : Fin M, v i ^ (2 * (N - M))) *
            (Real.exp (-∑ i : Fin M, lamDiag i * v i ^ 2) *
              Real.exp (-∑ p : StrictLowerIdx M, lamDiag p.1.1 * ‖w p‖ ^ 2)) :=
          mul_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hv_pos i).le _) (by positivity)
        have hnn3 : 0 ≤ 2 ^ M * (∏ i : Fin M, v i ^ (2 * (N - 1 - (i : ℕ)) + 1)) *
            Real.exp (-∑ i : Fin M, lamDiag i * v i ^ 2) :=
          mul_nonneg (mul_nonneg (by positivity)
            (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hv_pos i).le _)) (by positivity)
        have hnn4 : 0 ≤ Real.exp (-∑ p : StrictLowerIdx M, lamDiag p.1.1 * ‖w p‖ ^ 2) := by
          positivity
        rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hnn3]
        congr 1
        have hpow_comb :
            (∏ i : Fin M, v i ^ (2 * (M - 1 - (i : ℕ)) + 1)) *
                (∏ i : Fin M, v i ^ (2 * (N - M))) =
              ∏ i : Fin M, v i ^ (2 * (N - 1 - (i : ℕ)) + 1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← pow_add]
          congr 1
          omega
        calc (2 ^ M * ∏ i : Fin M, v i ^ (2 * (M - 1 - (i : ℕ)) + 1)) *
              ((∏ i : Fin M, v i ^ (2 * (N - M))) *
                (Real.exp (-∑ i : Fin M, lamDiag i * v i ^ 2) *
                  Real.exp (-∑ p : StrictLowerIdx M, lamDiag p.1.1 * ‖w p‖ ^ 2)))
            = (2 ^ M * ((∏ i : Fin M, v i ^ (2 * (M - 1 - (i : ℕ)) + 1)) *
                  (∏ i : Fin M, v i ^ (2 * (N - M)))) *
                Real.exp (-∑ i : Fin M, lamDiag i * v i ^ 2)) *
                Real.exp (-∑ p : StrictLowerIdx M, lamDiag p.1.1 * ‖w p‖ ^ 2) := by ring
          _ = (2 ^ M * (∏ i : Fin M, v i ^ (2 * (N - 1 - (i : ℕ)) + 1)) *
                Real.exp (-∑ i : Fin M, lamDiag i * v i ^ 2)) *
                Real.exp (-∑ p : StrictLowerIdx M, lamDiag p.1.1 * ‖w p‖ ^ 2) := by
                rw [hpow_comb]
      rw [withDensity_congr_ae h_eq_ae]
      have hd1_m : Measurable d1 := by fun_prop
      have hd2_m : Measurable d2 := by fun_prop
      have : SigmaFinite
          ((volume.restrict (Set.pi Set.univ fun _ : Fin M ↦ Set.Ioi (0 : ℝ))).withDensity d1) :=
        SigmaFinite.withDensity _
      have : SigmaFinite ((volume : Measure (StrictLowerIdx M → ℂ)).withDensity d2) :=
        SigmaFinite.withDensity _
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [withDensity_apply _ (hs.prod ht), withDensity_apply _ hs, withDensity_apply _ ht,
        setLIntegral_prod (fun x : (Fin M → ℝ) × (StrictLowerIdx M → ℂ) ↦ d1 x.1 * d2 x.2)
          (hd1_m.comp measurable_fst |>.mul (hd2_m.comp measurable_snd)).aemeasurable]
      simp_rw [lintegral_const_mul _ hd2_m]
      exact lintegral_mul_const _ hd1_m
    have hdiag_eq := diag_withDensity_eq_bartlett hMN hlam
    have hoff_eq := offDiag_withDensity_eq_properComplexGaussian hlam
    let c₁ : ℝ := (∏ i : Fin M, Real.Gamma ((N - (i : ℕ) : ℕ) : ℝ)) *
      (∏ i : Fin M, lamDiag i ^ (-(N - (i : ℕ) : ℤ)))
    let c₂ : ℝ := Real.pi ^ (M * (M - 1) / 2) * (∏ i : Fin M, lamDiag i ^ (-(i : ℤ)))
    let ν₁ := (bartlettDiagCoord N M).map (fun v i ↦ (Real.sqrt (lamDiag i))⁻¹ * v i)
    let ν₂ := (properComplexGaussianMeasure (0 : StrictLowerIdx M → ℂ) 1).map
      (fun w p ↦ ((Real.sqrt (lamDiag p.1.1))⁻¹ : ℂ) * w p)
    have hc1_nn : 0 ≤ c₁ := mul_nonneg
      (Finset.prod_nonneg fun i _ ↦ Real.Gamma_nonneg_of_nonneg (by positivity))
      (Finset.prod_nonneg fun i _ ↦ (zpow_pos (hlam i) _).le)
    have hc2_nn : 0 ≤ c₂ := mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ ↦ (zpow_pos (hlam i) _).le)
    have : IsProbabilityMeasure (bartlettDiagCoord N M) :=
      isProbabilityMeasure_bartlettDiagCoord hMN
    have : IsProbabilityMeasure ν₁ := inferInstance
    have : IsProbabilityMeasure ν₂ := inferInstance
    have hc_prod : c₁ * c₂ =
        complexMultivariateGamma M (N : ℝ) * (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ)) := by
      rw [complexMultivariateGamma_def]
      have hgam : (∏ i : Fin M, Real.Gamma ((N - (i : ℕ) : ℕ) : ℝ)) =
          ∏ i : Fin M, Real.Gamma ((N : ℝ) - (i : ℝ)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_sub (by omega)]
      have hlam_p : (∏ i : Fin M, lamDiag i ^ (-(N - (i : ℕ) : ℤ))) *
            (∏ i : Fin M, lamDiag i ^ (-(i : ℤ))) =
          (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ)) := by
        rw [← Finset.prod_mul_distrib]
        have hpt : (∏ i : Fin M, lamDiag i ^ (-(N - (i : ℕ) : ℤ)) * lamDiag i ^ (-(i : ℤ))) =
            ∏ i : Fin M, lamDiag i ^ (-(N : ℤ)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← zpow_add₀ (hlam i).ne']
          congr 1
          omega
        rw [hpt, Finset.prod_zpow]
      calc c₁ * c₂
          = (Real.pi ^ (M * (M - 1) / 2) * ∏ i : Fin M, Real.Gamma ((N - (i : ℕ) : ℕ) : ℝ)) *
              ((∏ i : Fin M, lamDiag i ^ (-(N - (i : ℕ) : ℤ))) *
                (∏ i : Fin M, lamDiag i ^ (-(i : ℤ)))) := by
              dsimp only [c₁, c₂]; ring
        _ = (Real.pi ^ (M * (M - 1) / 2) * ∏ i : Fin M, Real.Gamma ((N : ℝ) - (i : ℝ))) *
              (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ)) := by rw [hgam, hlam_p]
    have hmap_prod : ν₁.prod ν₂ = (bartlettCoordMeasure N M).map (scaleHermTri lamDiag) := by
      have hf1 : Measurable (fun v : Fin M → ℝ ↦ fun i ↦ (Real.sqrt (lamDiag i))⁻¹ * v i) := by
        fun_prop
      have hf2 : Measurable (fun w : StrictLowerIdx M → ℂ ↦
          fun p ↦ ((Real.sqrt (lamDiag p.1.1))⁻¹ : ℂ) * w p) := by
        fun_prop
      rw [bartlettCoordMeasure_def, Measure.map_prod_map _ _ hf1 hf2]
      rfl
    have hwd1 :
        (volume.restrict (Set.pi Set.univ fun _ : Fin M ↦ Set.Ioi (0 : ℝ))).withDensity d1 =
          ENNReal.ofReal c₁ • ν₁ := hdiag_eq
    have hwd2 : (volume : Measure (StrictLowerIdx M → ℂ)).withDensity d2 =
        ENNReal.ofReal c₂ • ν₂ := hoff_eq
    rw [hvol, hd_prod, hwd1, hwd2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul hc1_nn, hc_prod, hmap_prod]
  rw [laguerreConeMeasure_def, ← map_cholesky_hermitianLebesgue M,
    map_withDensity_of_measurable _ (measurable_hermTriGram M) hdens_meas, hwd, hprod_cone,
    Measure.map_smul _ (measurable_hermTriGram M).aemeasurable,
    Measure.map_map (measurable_hermTriGram M) (measurable_scaleHermTri lamDiag)]
  rfl

end ConeToBartlett

/-! ### 3. Inductive Complex Bartlett Theorem and Cone-to-Wishart Equivalence -/

section ComplexBartlett

private lemma properComplexGaussianMeasure_star (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z : ι → ℂ ↦ star z) =
      properComplexGaussianMeasure (0 : ι → ℂ) 1 := by
  let c2r := complexToRealEuclidean ι
  have hinj : Function.Injective (Measure.map c2r) := fun μ ν h ↦ by
    rw [← Measure.map_id (μ := μ), ← Measure.map_id (μ := ν)]
    have hid : ((c2r.symm : EuclideanSpace ℝ (ι ⊕ ι) → _) ∘ c2r) = id := funext c2r.left_inv
    rw [← hid, ← Measure.map_map c2r.symm.continuous.measurable c2r.continuous.measurable,
      ← Measure.map_map c2r.symm.continuous.measurable c2r.continuous.measurable, h]
  apply hinj
  have hstar_meas : Measurable (fun z : ι → ℂ ↦ star z) := by fun_prop
  let R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)))
  have hcomp : ((c2r : (ι → ℂ) → EuclideanSpace ℝ (ι ⊕ ι)) ∘ fun z : ι → ℂ ↦ star z) =
      (fun x : EuclideanSpace ℝ (ι ⊕ ι) ↦ R.toEuclideanLin x + 0) ∘ c2r := by
    ext z k
    dsimp only [Function.comp_apply, c2r]
    rw [add_zero]
    change (complexToRealEuclidean ι (star z)).ofLp k =
      (R *ᵥ (complexToRealEuclidean ι z).ofLp) k
    rw [Matrix.mulVec_diagonal]
    rcases k with i | i <;> simp
  have hR_cov : R * complexGaussianRealCovariance (1 : Matrix ι ι ℂ) * Rᵀ =
      complexGaussianRealCovariance (1 : Matrix ι ι ℂ) := by
    rw [complexGaussianRealCovariance_def, Matrix.realify_one, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, show Rᵀ = R from Matrix.diagonal_transpose _]
    congr 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext a
    rcases a with i | i <;> simp
  have hL : ((properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z ↦ star z)).map c2r =
      (multivariateGaussian (c2r 0) (complexGaussianRealCovariance (1 : Matrix ι ι ℂ))).map
        (fun x ↦ R.toEuclideanLin x + 0) := by
    rw [Measure.map_map c2r.continuous.measurable hstar_meas, hcomp,
      ← Measure.map_map (by fun_prop) c2r.continuous.measurable,
      map_complexToRealEuclidean_properComplexGaussianMeasure]
  rw [hL, map_affine_multivariateGaussian _
    ((posSemidef_complexGaussianRealCovariance_iff _).mpr Matrix.PosDef.one.posSemidef) R 0,
    hR_cov, map_complexToRealEuclidean_properComplexGaussianMeasure]
  simp only [c2r, map_zero, add_zero]

private lemma properComplexGaussianMeasure_sumEquivProd (ι κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] :
    (properComplexGaussianMeasure (0 : ι ⊕ κ → ℂ) 1).map
        (fun v : ι ⊕ κ → ℂ ↦ (fun i ↦ v (Sum.inl i), fun j ↦ v (Sum.inr j))) =
      (properComplexGaussianMeasure (0 : ι → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : κ → ℂ) 1) := by
  let e := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℂ)
  have hvp : MeasurePreserving e (volume : Measure (ι ⊕ κ → ℂ))
      ((volume : Measure (ι → ℂ)).prod (volume : Measure (κ → ℂ))) := by
    simpa [Measure.volume_eq_prod] using
      MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℂ)
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  have he_m : Measurable (fun v : ι ⊕ κ → ℂ ↦ (fun i ↦ v (Sum.inl i), fun j ↦ v (Sum.inr j))) :=
    (by fun_prop)
  rw [Measure.map_apply he_m (hs.prod ht),
    properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one,
    properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one,
    properComplexGaussianMeasure_eq_withDensity _ Matrix.PosDef.one,
    withDensity_apply _ (he_m (hs.prod ht)), withDensity_apply _ hs, withDensity_apply _ ht]
  have hpre : ((fun v : ι ⊕ κ → ℂ ↦ (fun i ↦ v (Sum.inl i), fun j ↦ v (Sum.inr j))) ⁻¹'
      (s ×ˢ t)) = e ⁻¹' (s ×ˢ t) := rfl
  have hcongr :
      ∫⁻ a in e ⁻¹' (s ×ˢ t), properComplexGaussianPDF (0 : ι ⊕ κ → ℂ) 1 a =
        ∫⁻ a in e ⁻¹' (s ×ˢ t),
          properComplexGaussianPDF (0 : ι ⊕ κ → ℂ) 1 (e.symm (e a)) :=
    setLIntegral_congr_fun (e.measurable (hs.prod ht)) fun a _ ↦ by rw [e.symm_apply_apply a]
  have htrans :
      ∫⁻ a in e ⁻¹' (s ×ˢ t), properComplexGaussianPDF (0 : ι ⊕ κ → ℂ) 1 (e.symm (e a)) =
        ∫⁻ b in s ×ˢ t, properComplexGaussianPDF (0 : ι ⊕ κ → ℂ) 1 (e.symm b)
          ∂((volume : Measure (ι → ℂ)).prod (volume : Measure (κ → ℂ))) :=
    hvp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun y ↦ properComplexGaussianPDF (0 : ι ⊕ κ → ℂ) 1 (e.symm y)) (s ×ˢ t)
  rw [hpre, hcongr, htrans, setLIntegral_prod
    (fun b : (ι → ℂ) × (κ → ℂ) ↦ properComplexGaussianPDF (0 : ι ⊕ κ → ℂ) 1 (e.symm b))
    ((measurable_properComplexGaussianPDF _ _).comp e.symm.measurable :
      Measurable fun b : (ι → ℂ) × (κ → ℂ) ↦
        properComplexGaussianPDF (0 : ι ⊕ κ → ℂ) 1 (e.symm b)).aemeasurable]
  have hpdf_split : ∀ (x : ι → ℂ) (y : κ → ℂ),
      properComplexGaussianPDF (0 : ι ⊕ κ → ℂ) 1 (e.symm (x, y)) =
        properComplexGaussianPDF (0 : ι → ℂ) 1 x *
          properComplexGaussianPDF (0 : κ → ℂ) 1 y := fun x y ↦ by
    simp only [properComplexGaussianPDF_eq_ofReal,
      properComplexGaussianPDFReal_of_posDef _ _ Matrix.PosDef.one,
      Matrix.det_one, Complex.one_re, mul_one, sub_zero, inv_one, Matrix.one_mulVec]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hsum_e : (star (e.symm (x, y)) ⬝ᵥ e.symm (x, y)).re =
        (star x ⬝ᵥ x).re + (star y ⬝ᵥ y).re := by
      simp only [dotProduct, Fintype.sum_sum_type, Complex.add_re, Complex.re_sum]
      rfl
    rw [hsum_e, neg_add, Real.exp_add, Fintype.card_sum, pow_add]
    ring
  simp_rw [hpdf_split, lintegral_const_mul _ (measurable_properComplexGaussianPDF _ _)]
  exact lintegral_mul_const _ (measurable_properComplexGaussianPDF _ _)

private def strictLowerIdxSuccEquiv (q : ℕ) :
    StrictLowerIdx (q + 1) ≃ StrictLowerIdx q ⊕ Fin q where
  toFun idx :=
    if hi : (idx.1.1 : ℕ) < q then
      Sum.inl ⟨(⟨idx.1.1.1, hi⟩, ⟨idx.1.2.1, lt_trans idx.2 hi⟩), idx.2⟩
    else Sum.inr ⟨idx.1.2.1, by have := idx.1.1.isLt; have := idx.2; omega⟩
  invFun
    | Sum.inl idx₀ => ⟨(idx₀.1.1.castSucc, idx₀.1.2.castSucc), idx₀.2⟩
    | Sum.inr j => ⟨(Fin.last q, j.castSucc), j.isLt⟩
  left_inv idx := by
    rcases idx with ⟨⟨i, j⟩, hij⟩; dsimp only; split_ifs with hi
    · exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    · have hi1 : (i : ℕ) = q := by have := i.isLt; omega
      exact Subtype.ext (Prod.ext (Fin.ext (by simp [Fin.val_last, hi1])) (Fin.ext rfl))
  right_inv x := by rcases x with ⟨⟨i, j⟩, _⟩ | j; exacts [by simp [i.isLt], by simp]

private def appendHermTriCoord (q : ℕ)
    (p : HermTriCoord q × (Fin q → ℂ) × ℝ) : HermTriCoord (q + 1) :=
  (Fin.lastCases p.2.2 p.1.1, fun idx ↦ Sum.elim p.1.2 p.2.1 (strictLowerIdxSuccEquiv q idx))

@[local fun_prop] private lemma measurable_appendHermTriCoord (q : ℕ) :
    Measurable (appendHermTriCoord q) := by
  refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_) (Measurable.of_eval fun idx ↦ ?_)
  · induction i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact measurable_snd.comp measurable_snd
    | cast j =>
      simp only [Fin.lastCases_castSucc]
      exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
  · cases h : strictLowerIdxSuccEquiv q idx with
    | inl idx₀ =>
      simp only [Sum.elim_inl]
      exact (measurable_pi_apply idx₀).comp (measurable_snd.comp measurable_fst)
    | inr j =>
      simp only [Sum.elim_inr]
      exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)

private lemma bartlettCoordMeasure_succ {N q : ℕ} (hqN : q + 1 ≤ N) :
    ((bartlettCoordMeasure N q).prod
        ((properComplexGaussianMeasure (0 : Fin q → ℂ) 1).prod
          ((gammaMeasure ((N - q : ℕ) : ℝ) 1).map Real.sqrt))).map
        (appendHermTriCoord q) =
      bartlettCoordMeasure N (q + 1) := by
  have := isProbabilityMeasure_bartlettDiagCoord (by omega : q ≤ N)
  have := isProbabilityMeasure_bartlettCoordMeasure (by omega : q ≤ N)
  have := isProbabilityMeasure_bartlettCoordMeasure hqN
  have hnq_pos : 0 < ((N - q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - q)
  have := isProbabilityMeasure_gammaMeasure hnq_pos one_pos
  have hprob_r : IsProbabilityMeasure ((gammaMeasure ((N - q : ℕ) : ℝ) 1).map Real.sqrt) :=
    inferInstance
  let νdiag := bartlettDiagCoord N q
  let νoff := properComplexGaussianMeasure (0 : StrictLowerIdx q → ℂ) 1
  let νl := properComplexGaussianMeasure (0 : Fin q → ℂ) 1
  let νr := (gammaMeasure ((N - q : ℕ) : ℝ) 1).map Real.sqrt
  let e1 : (HermTriCoord q × (Fin q → ℂ) × ℝ) ≃ᵐ (HermTriCoord q × ℝ × (Fin q → ℂ)) :=
    (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm
  let e2 := (MeasurableEquiv.prodAssoc : (HermTriCoord q × ℝ × (Fin q → ℂ)) ≃ᵐ _)
  let e3 : ((Fin q → ℝ) × (StrictLowerIdx q → ℂ) × ℝ × (Fin q → ℂ)) ≃ᵐ
      ((Fin q → ℝ) × ((StrictLowerIdx q → ℂ) × ℝ) × (Fin q → ℂ)) :=
    (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc.symm
  let e4 : ((Fin q → ℝ) × ((StrictLowerIdx q → ℂ) × ℝ) × (Fin q → ℂ)) ≃ᵐ
      ((Fin q → ℝ) × (ℝ × (StrictLowerIdx q → ℂ)) × (Fin q → ℂ)) :=
    (MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _))
  let e5 : ((Fin q → ℝ) × (ℝ × (StrictLowerIdx q → ℂ)) × (Fin q → ℂ)) ≃ᵐ
      ((Fin q → ℝ) × ℝ × (StrictLowerIdx q → ℂ) × (Fin q → ℂ)) :=
    (MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodAssoc
  let e6 := (MeasurableEquiv.prodAssoc.symm :
    ((Fin q → ℝ) × ℝ × (StrictLowerIdx q → ℂ) × (Fin q → ℂ)) ≃ᵐ _)
  let swap := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))
  have mp : MeasurePreserving swap ((νdiag.prod νoff).prod (νl.prod νr))
      ((νdiag.prod νr).prod (νoff.prod νl)) :=
    ((measurePreserving_prodAssoc _ _ _).symm).comp <|
      ((MeasurePreserving.id _).prod (measurePreserving_prodAssoc _ _ _)).comp <|
      ((MeasurePreserving.id _).prod (Measure.measurePreserving_swap.prod
        (MeasurePreserving.id _))).comp <|
      ((MeasurePreserving.id _).prod (measurePreserving_prodAssoc _ _ _).symm).comp <|
      (measurePreserving_prodAssoc _ _ _).comp
        ((MeasurePreserving.id _).prod Measure.measurePreserving_swap)
  have hswap : ((bartlettCoordMeasure N q).prod (νl.prod νr)).map swap =
      (νdiag.prod νr).prod (νoff.prod νl) := by rw [bartlettCoordMeasure_def]; exact mp.map_eq
  let f1 : (Fin q → ℝ) × ℝ → (Fin (q + 1) → ℝ) := fun p ↦ Fin.lastCases p.2 p.1
  let f2 : (StrictLowerIdx q → ℂ) × (Fin q → ℂ) → (StrictLowerIdx (q + 1) → ℂ) :=
    fun p idx ↦ Sum.elim p.1 p.2 (strictLowerIdxSuccEquiv q idx)
  have hf1_m : Measurable f1 := Measurable.of_eval fun i ↦ by
    induction i using Fin.lastCases with
    | last => rw [show (fun p : (Fin q → ℝ) × ℝ ↦ f1 p (Fin.last q)) = Prod.snd from
        funext fun _ ↦ by simp [f1]]; exact measurable_snd
    | cast j => rw [show (fun p : (Fin q → ℝ) × ℝ ↦ f1 p j.castSucc) = fun p ↦ p.1 j from
        funext fun _ ↦ by simp [f1]]; exact (measurable_pi_apply j).comp measurable_fst
  have hf2_m : Measurable f2 := Measurable.of_eval fun idx ↦ by
    cases h : strictLowerIdxSuccEquiv q idx with
    | inl idx₀ =>
      rw [show (fun p : (StrictLowerIdx q → ℂ) × (Fin q → ℂ) ↦ f2 p idx) = fun p ↦ p.1 idx₀ from
        funext fun _ ↦ by simp [f2, h]]; exact (measurable_pi_apply idx₀).comp measurable_fst
    | inr j =>
      rw [show (fun p : (StrictLowerIdx q → ℂ) × (Fin q → ℂ) ↦ f2 p idx) = fun p ↦ p.2 j from
        funext fun _ ↦ by simp [f2, h]]; exact (measurable_pi_apply j).comp measurable_snd
  have hcomp_app : appendHermTriCoord q = Prod.map f1 f2 ∘ swap := rfl
  have hdiag_eq : (νdiag.prod νr).map f1 = bartlettDiagCoord N (q + 1) := by
    have hprob_succ (i : Fin (q + 1)) :
        IsProbabilityMeasure ((gammaMeasure ((N - (i : ℕ) : ℕ) : ℝ) 1).map Real.sqrt) :=
      have hi : 0 < ((N - (i : ℕ) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - (i : ℕ))
      have := isProbabilityMeasure_gammaMeasure hi one_pos
      inferInstance
    have (i : Fin q) :
        IsProbabilityMeasure ((gammaMeasure ((N - (i : ℕ) : ℕ) : ℝ) 1).map Real.sqrt) :=
      hprob_succ i.castSucc
    rw [bartlettDiagCoord_def]
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : f1 ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun j : Fin q ↦ s j.castSucc) ×ˢ s (Fin.last q) := by
      ext ⟨v, r⟩
      simp only [f1, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      refine ⟨fun hv ↦ ⟨fun j ↦ by simpa using hv j.castSucc, by simpa using hv (Fin.last q)⟩,
        fun ⟨hv, hr⟩ i ↦ ?_⟩
      induction i using Fin.lastCases with
      | last => simpa using hr
      | cast j => simpa using hv j
    rw [Measure.map_apply hf1_m (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod]
    change νdiag (Set.univ.pi fun j : Fin q ↦ s j.castSucc) * νr (s (Fin.last q)) = _
    rw [show νdiag = bartlettDiagCoord N q from rfl, bartlettDiagCoord_def,
      Measure.pi_pi _ fun j : Fin q ↦ s j.castSucc, Fin.prod_univ_castSucc]
    rfl
  have hoff_eq : (νoff.prod νl).map f2 =
      properComplexGaussianMeasure (0 : StrictLowerIdx (q + 1) → ℂ) 1 := by
    rw [show νoff = properComplexGaussianMeasure (0 : StrictLowerIdx q → ℂ) 1 from rfl,
      show νl = properComplexGaussianMeasure (0 : Fin q → ℂ) 1 from rfl,
      ← properComplexGaussianMeasure_sumEquivProd (StrictLowerIdx q) (Fin q),
      Measure.map_map hf2_m (by fun_prop)]
    have hsub : (f2 ∘ fun v : StrictLowerIdx q ⊕ Fin q → ℂ ↦
          (fun i ↦ v (Sum.inl i), fun j ↦ v (Sum.inr j))) =
        fun v ↦ v ∘ strictLowerIdxSuccEquiv q := by
      ext v idx; cases h : strictLowerIdxSuccEquiv q idx <;> simp [f2, h]
    rw [hsub]
    have h1 := map_comp_properComplexGaussianMeasure (0 : StrictLowerIdx q ⊕ Fin q → ℂ)
      Matrix.PosDef.one.posSemidef (strictLowerIdxSuccEquiv q)
    have hmat : (1 : Matrix (StrictLowerIdx q ⊕ Fin q) (StrictLowerIdx q ⊕ Fin q) ℂ).submatrix
        (strictLowerIdxSuccEquiv q) (strictLowerIdxSuccEquiv q) = 1 := by
      ext a b; simp [Matrix.one_apply, (strictLowerIdxSuccEquiv q).injective.eq_iff]
    rwa [hmat] at h1
  rw [hcomp_app, ← Measure.map_map (hf1_m.prodMap hf2_m) swap.measurable, hswap,
    ← Measure.map_prod_map _ _ hf1_m hf2_m, hdiag_eq, hoff_eq, bartlettCoordMeasure_def]

private lemma exists_complement_isometry {N q : ℕ} (hqN : q ≤ N)
    {Q₀ : Matrix (Fin N) (Fin q) ℂ} (hQ₀ : Q₀ᴴ * Q₀ = 1) :
    ∃ U : Matrix (Fin (N - q)) (Fin N) ℂ,
      U * Uᴴ = 1 ∧ U * Q₀ = 0 ∧
        ∀ z : Fin N → ℂ,
          star (Q₀ᴴ *ᵥ z) ⬝ᵥ (Q₀ᴴ *ᵥ z) + star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = star z ⬝ᵥ z := by
  let P : Matrix (Fin N) (Fin N) ℂ := 1 - Q₀ * Q₀ᴴ
  let pL : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) := Matrix.toEuclideanLin P
  let qL : EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) := Matrix.toEuclideanLin Q₀
  have hP_herm : Pᴴ = P := by
    simp [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul]
  have hPQ : P * Q₀ = 0 := by
    simp [P, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hQ₀]
  have hP_idem : P * P = P := by
    calc P * P = P * 1 - P * (Q₀ * Q₀ᴴ) := by simp [P, Matrix.mul_sub]
      _ = P - (P * Q₀) * Q₀ᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = P := by rw [hPQ, Matrix.zero_mul, sub_zero]
  have hqL_inj : Function.Injective qL := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : Q₀ *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
    have h1 : x.ofLp = 0 := by
      calc x.ofLp = (Q₀ᴴ * Q₀) *ᵥ x.ofLp := by rw [hQ₀, Matrix.one_mulVec]
        _ = Q₀ᴴ *ᵥ (Q₀ *ᵥ x.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    exact WithLp.ofLp_injective 2 h1
  have hker : pL.ker = qL.range := by
    ext x
    constructor
    · intro hx
      have hPx : P *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp hx
      refine ⟨WithLp.toLp 2 (Q₀ᴴ *ᵥ x.ofLp), WithLp.ofLp_injective 2 ?_⟩
      change Q₀ *ᵥ (Q₀ᴴ *ᵥ x.ofLp) = x.ofLp
      have hsub : x.ofLp - Q₀ *ᵥ (Q₀ᴴ *ᵥ x.ofLp) = P *ᵥ x.ofLp := by
        simp [P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      exact (sub_eq_zero.mp (hsub.trans hPx)).symm
    · rintro ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      apply WithLp.ofLp_injective 2
      change P *ᵥ (Q₀ *ᵥ y.ofLp) = 0
      rw [Matrix.mulVec_mulVec, hPQ, Matrix.zero_mulVec]
  have hdim : Module.finrank ℂ (LinearMap.range pL) = N - q := by
    have h1 := LinearMap.finrank_range_add_finrank_ker pL
    rw [hker, LinearMap.finrank_range_of_inj hqL_inj, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h1
    omega
  let b : OrthonormalBasis (Fin (N - q)) ℂ (LinearMap.range pL) :=
    (stdOrthonormalBasis ℂ (LinearMap.range pL)).reindex (finCongr hdim)
  let U : Matrix (Fin (N - q)) (Fin N) ℂ :=
    Matrix.of fun i r ↦ star (((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin N)).ofLp r)
  have hinner_b (i : Fin (N - q)) (x : EuclideanSpace ℂ (Fin N)) :
      (U *ᵥ x.ofLp) i = ⟪(b i : LinearMap.range pL),
        (⟨pL x, LinearMap.mem_range_self pL x⟩ : LinearMap.range pL)⟫_ℂ := by
    obtain ⟨y, hy⟩ := (b i).2
    have hbi : P *ᵥ ((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin N)).ofLp =
        ((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin N)).ofLp := by
      have : pL (b i : EuclideanSpace ℂ (Fin N)) = (b i : EuclideanSpace ℂ (Fin N)) := by
        rw [← hy]
        apply WithLp.ofLp_injective 2
        change P *ᵥ (P *ᵥ y.ofLp) = P *ᵥ y.ofLp
        rw [Matrix.mulVec_mulVec, hP_idem]
      exact congrArg WithLp.ofLp this
    calc (U *ᵥ x.ofLp) i
        = star (((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin N)).ofLp) ⬝ᵥ x.ofLp := rfl
      _ = star (P *ᵥ ((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin N)).ofLp) ⬝ᵥ x.ofLp := by
          rw [hbi]
      _ = star (((b i : LinearMap.range pL) : EuclideanSpace ℂ (Fin N)).ofLp) ⬝ᵥ (P *ᵥ x.ofLp) := by
          rw [Matrix.star_mulVec, hP_herm, ← Matrix.dotProduct_mulVec]
      _ = ⟪(b i : LinearMap.range pL),
            (⟨pL x, LinearMap.mem_range_self pL x⟩ : LinearMap.range pL)⟫_ℂ := by
          simp [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
            show (pL x).ofLp = P *ᵥ x.ofLp from rfl]
  refine ⟨U, ?_, ?_, fun z ↦ ?_⟩
  · ext i j
    have horth := orthonormal_iff_ite.mp b.orthonormal i j
    simpa [U, Matrix.mul_apply, Matrix.one_apply, Submodule.coe_inner,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using horth
  · ext i j
    have hp0 : pL (WithLp.toLp 2 (Q₀ *ᵥ Pi.single j 1)) = 0 := by
      apply WithLp.ofLp_injective 2
      change P *ᵥ (Q₀ *ᵥ Pi.single j 1) = 0
      rw [Matrix.mulVec_mulVec, hPQ, Matrix.zero_mulVec]
    have h0 : (U *ᵥ (Q₀ *ᵥ Pi.single j 1)) i = 0 := by
      rw [hinner_b i (WithLp.toLp 2 (Q₀ *ᵥ Pi.single j 1))]
      simp only [Submodule.coe_inner]
      rw [hp0]
      exact inner_zero_right _
    have hcol : Q₀.col j = Q₀ *ᵥ Pi.single j 1 := by ext r; simp [Matrix.mulVec_single]
    change (U *ᵥ Q₀.col j) i = 0
    rw [hcol, h0]
  · let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 z
    let u : LinearMap.range pL := ⟨pL x, LinearMap.mem_range_self pL x⟩
    have hparseval := b.sum_inner_mul_inner u u
    have hsum : star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = ∑ i : Fin (N - q), ⟪u, b i⟫_ℂ * ⟪b i, u⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change star ((U *ᵥ x.ofLp) i) * (U *ᵥ x.ofLp) i = _
      rw [hinner_b i x, Complex.star_def, inner_conj_symm]
    have hUnorm : star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = star z ⬝ᵥ (P *ᵥ z) := by
      rw [hsum, hparseval]
      change ⟪pL x, pL x⟫_ℂ = _
      simp only [EuclideanSpace.inner_eq_star_dotProduct, x,
        show (pL (WithLp.toLp 2 z)).ofLp = P *ᵥ z from rfl]
      rw [dotProduct_comm, Matrix.star_mulVec, hP_herm, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hP_idem]
    have hQnorm : star (Q₀ᴴ *ᵥ z) ⬝ᵥ (Q₀ᴴ *ᵥ z) = star z ⬝ᵥ ((Q₀ * Q₀ᴴ) *ᵥ z) := by
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec]
    rw [hUnorm, hQnorm]
    simp [P, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]

private def mergeLastCol {N q : ℕ} (p : Matrix (Fin N) (Fin q) ℂ × (Fin N → ℂ)) :
    Matrix (Fin N) (Fin (q + 1)) ℂ :=
  Matrix.of fun row c ↦ Fin.lastCases (p.2 row) (fun j ↦ p.1 row j) c

private lemma measurable_mergeLastCol {N q : ℕ} : Measurable (@mergeLastCol N q) := by
  refine Measurable.of_eval_matrix _ fun row c ↦ ?_
  induction c using Fin.lastCases with
  | last =>
    rw [show (fun p : Matrix (Fin N) (Fin q) ℂ × (Fin N → ℂ) ↦
        mergeLastCol p row (Fin.last q)) = fun p ↦ p.2 row from
      funext fun _ ↦ by simp [mergeLastCol]]
    exact (measurable_pi_apply row).comp measurable_snd
  | cast j =>
    rw [show (fun p : Matrix (Fin N) (Fin q) ℂ × (Fin N → ℂ) ↦
        mergeLastCol p row j.castSucc) = fun p ↦ p.1 row j from
      funext fun _ ↦ by simp [mergeLastCol]]
    exact Matrix.measurable_apply.comp measurable_fst

private lemma mergeLastCol_splitLastCol {N q : ℕ} (Z : Matrix (Fin N) (Fin (q + 1)) ℂ) :
    mergeLastCol (Matrix.of fun r (j : Fin q) ↦ Z r j.castSucc, fun r ↦ Z r (Fin.last q)) = Z := by
  ext row c; induction c using Fin.lastCases <;> simp [mergeLastCol]

private lemma hermTriGram_appendHermTriCoord {N q : ℕ}
    {Z₀ : Matrix (Fin N) (Fin q) ℂ}
    {x₀ : HermTriCoord q} (hGram : (hermTriGram q x₀).1 = Z₀ᴴ * Z₀)
    {Q₀ : Matrix (Fin N) (Fin q) ℂ} (hQL : Q₀ * (hermTriMatrix q x₀)ᴴ = Z₀)
    {U : Matrix (Fin (N - q)) (Fin N) ℂ}
    (hU : ∀ z : Fin N → ℂ,
      star (Q₀ᴴ *ᵥ z) ⬝ᵥ (Q₀ᴴ *ᵥ z) + star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = star z ⬝ᵥ z)
    (z : Fin N → ℂ) :
    (hermTriGram (q + 1) (appendHermTriCoord q (x₀, star (Q₀ᴴ *ᵥ z),
        Real.sqrt (star (U *ᵥ z) ⬝ᵥ (U *ᵥ z)).re))).1 =
      (mergeLastCol (Z₀, z))ᴴ * mergeLastCol (Z₀, z) := by
  let L₀ := hermTriMatrix q x₀
  let y : Fin q → ℂ := star (Q₀ᴴ *ᵥ z)
  let r : ℝ := Real.sqrt (star (U *ᵥ z) ⬝ᵥ (U *ᵥ z)).re
  let x := appendHermTriCoord q (x₀, y, r)
  let L := hermTriMatrix (q + 1) x
  let Z := mergeLastCol (Z₀, z)
  have hL_cast : ∀ i j : Fin q, L i.castSucc j.castSucc = L₀ i j := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · dsimp only [L, L₀]
      rw [hermTriMatrix_apply_of_lt _ (Fin.castSucc_lt_castSucc_iff.mpr hij),
        hermTriMatrix_apply_of_lt _ hij]
    · simp [L, L₀, x, appendHermTriCoord]
    · have hc : j.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hji
      dsimp only [L, L₀]
      rw [hermTriMatrix_apply_of_gt _ hc, hermTriMatrix_apply_of_gt _ hji]
      dsimp only [x, appendHermTriCoord]
      have hiff : strictLowerIdxSuccEquiv q ⟨(i.castSucc, j.castSucc), hc⟩ =
          Sum.inl ⟨(i, j), hji⟩ := by simp [strictLowerIdxSuccEquiv, i.isLt]
      rw [hiff, Sum.elim_inl]
  have hL_cast_last : ∀ i : Fin q, L i.castSucc (Fin.last q) = 0 := fun i ↦
    hermTriMatrix_apply_of_lt _ (Fin.castSucc_lt_last i)
  have hL_last_cast : ∀ j : Fin q, L (Fin.last q) j.castSucc = y j := fun j ↦ by
    dsimp only [L]
    rw [hermTriMatrix_apply_of_gt _ (Fin.castSucc_lt_last j)]
    dsimp only [x, appendHermTriCoord]
    have hiff : strictLowerIdxSuccEquiv q ⟨(Fin.last q, j.castSucc), Fin.castSucc_lt_last j⟩ =
        Sum.inr j := by simp [strictLowerIdxSuccEquiv]
    rw [hiff, Sum.elim_inr]
  have hL_last_last : L (Fin.last q) (Fin.last q) = (r : ℂ) := by simp [L, x, appendHermTriCoord]
  have hZ_cast : ∀ row : Fin N, ∀ j : Fin q, Z row j.castSucc = Z₀ row j := fun _ _ ↦ by
    simp [Z, mergeLastCol]
  have hZ_last : ∀ row : Fin N, Z row (Fin.last q) = z row := fun _ ↦ by simp [Z, mergeLastCol]
  have hbot : ∀ j : Fin q,
      (L * Lᴴ) (Fin.last q) j.castSucc = (Zᴴ * Z) (Fin.last q) j.castSucc := fun j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hL_last_last]
    have hterm : ∀ k : Fin q,
        L (Fin.last q) k.castSucc * Lᴴ k.castSucc j.castSucc = y k * star (L₀ j k) := fun k ↦ by
      rw [hL_last_cast k, Matrix.conjTranspose_apply, hL_cast j k]
    simp_rw [hterm]
    rw [Matrix.conjTranspose_apply, hL_cast_last j, star_zero, mul_zero, add_zero,
      Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply, hZ_last, hZ_cast]
    have hZcol : ∀ row : Fin N, Z₀ row j = ∑ k : Fin q, Q₀ row k * star (L₀ j k) := fun row ↦ by
      have h := congrFun (congrFun hQL row) j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, L₀] using h.symm
    simp_rw [hZcol, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [y, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply, dotProduct, star_sum,
      star_mul', star_star, Finset.sum_mul]
    refine Finset.sum_congr rfl fun row _ ↦ by ring
  rw [coe_hermTriGram]
  change L * Lᴴ = Zᴴ * Z
  ext a b
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last =>
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hL_last_last, Matrix.conjTranspose_apply,
        hL_last_last, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]
      have hsum_y : (∑ k : Fin q, L (Fin.last q) k.castSucc * Lᴴ k.castSucc (Fin.last q)) =
          star (Q₀ᴴ *ᵥ z) ⬝ᵥ (Q₀ᴴ *ᵥ z) := by
        simp only [Matrix.conjTranspose_apply, hL_last_cast, dotProduct, y, Pi.star_apply,
          star_star]
      have hU_nn : 0 ≤ (star (U *ᵥ z) ⬝ᵥ (U *ᵥ z)).re := by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
        simp_rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_re]
        exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
      have hU_im : (star (U *ᵥ z) ⬝ᵥ (U *ᵥ z)).im = 0 := by
        simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def]
        simp_rw [mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.ofReal_im,
          Finset.sum_const_zero]
      have hr_sq : ((r ^ 2 : ℝ) : ℂ) = star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) := by
        rw [Real.sq_sqrt hU_nn]; exact Complex.ext rfl hU_im.symm
      rw [hsum_y, hr_sq, hU z]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hZ_last, dotProduct]
    | cast j => exact hbot j
  | cast i =>
    induction b using Fin.lastCases with
    | last =>
      have hLH : (L * Lᴴ) i.castSucc (Fin.last q) = star ((L * Lᴴ) (Fin.last q) i.castSucc) := by
        simpa [Matrix.conjTranspose_apply] using
          (congrFun (congrFun (Matrix.isHermitian_mul_conjTranspose_self L).eq i.castSucc)
            (Fin.last q)).symm
      have hZH : (Zᴴ * Z) i.castSucc (Fin.last q) = star ((Zᴴ * Z) (Fin.last q) i.castSucc) := by
        simpa [Matrix.conjTranspose_apply] using
          (congrFun (congrFun (Matrix.isHermitian_conjTranspose_mul_self Z).eq i.castSucc)
            (Fin.last q)).symm
      rw [hLH, hZH, hbot i]
    | cast j =>
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hL_cast_last i, zero_mul, add_zero]
      have hterm : ∀ k : Fin q,
          L i.castSucc k.castSucc * Lᴴ k.castSucc j.castSucc = L₀ i k * L₀ᴴ k j := fun k ↦ by
        rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hL_cast i k, hL_cast j k]
      simp_rw [hterm]
      rw [← Matrix.mul_apply]
      have hg := congrFun (congrFun hGram i) j
      rw [coe_hermTriGram] at hg
      rw [hg, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun row _ ↦ by simp [hZ_cast]

private lemma map_projComplement_properComplexGaussianMeasure {N q : ℕ} (hqN : q + 1 ≤ N)
    {Q₀ : Matrix (Fin N) (Fin q) ℂ} (hQ₀ : Q₀ᴴ * Q₀ = 1)
    {U : Matrix (Fin (N - q)) (Fin N) ℂ} (hUU : U * Uᴴ = 1) (hUQ : U * Q₀ = 0) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
        (fun z : Fin N → ℂ ↦
          (star (Q₀ᴴ *ᵥ z), Real.sqrt (star (U *ᵥ z) ⬝ᵥ (U *ᵥ z)).re)) =
      (properComplexGaussianMeasure (0 : Fin q → ℂ) 1).prod
        ((gammaMeasure ((N - q : ℕ) : ℝ) 1).map Real.sqrt) := by
  let V : Matrix (Fin q ⊕ Fin (N - q)) (Fin N) ℂ :=
    Matrix.of fun a j ↦ match a with | Sum.inl i => Q₀ᴴ i j | Sum.inr i => U i j
  have hVV : V * Vᴴ = 1 := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        using congrFun (congrFun hQ₀ i) j
    · have h : (Q₀ᴴ * Uᴴ) i j = 0 := by
        have h' : (U * Q₀)ᴴ = 0 := by rw [hUQ, Matrix.conjTranspose_zero]
        rw [Matrix.conjTranspose_mul] at h'
        exact congrFun (congrFun h' i) j
      simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        using congrFun (congrFun hUQ i) j
    · simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        using congrFun (congrFun hUU i) j
  have haff : (properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map (fun z ↦ V *ᵥ z + 0) =
      properComplexGaussianMeasure (0 : Fin q ⊕ Fin (N - q) → ℂ) 1 := by
    simpa [hVV] using map_affine_properComplexGaussianMeasure
      (0 : Fin N → ℂ) Matrix.PosDef.one.posSemidef V 0
  have hsplit := properComplexGaussianMeasure_sumEquivProd (Fin q) (Fin (N - q))
  have hV_m : Measurable (fun z : Fin N → ℂ ↦ V *ᵥ z + 0) :=
    Measurable.of_eval fun a ↦ by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact (Finset.measurable_sum Finset.univ fun r _ ↦
        measurable_const.mul (measurable_pi_apply r)).add measurable_const
  have hsum_m : Measurable (fun v : Fin q ⊕ Fin (N - q) → ℂ ↦
      (fun i ↦ v (Sum.inl i), fun j ↦ v (Sum.inr j))) := by fun_prop
  rw [← haff, Measure.map_map hsum_m hV_m] at hsplit
  have hcomp1 : ((fun v : Fin q ⊕ Fin (N - q) → ℂ ↦
      (fun i ↦ v (Sum.inl i), fun j ↦ v (Sum.inr j))) ∘ (fun z ↦ V *ᵥ z + 0)) =
      fun z ↦ (Q₀ᴴ *ᵥ z, U *ᵥ z) := by
    ext z <;> simp [V, Matrix.mulVec, dotProduct]
  rw [hcomp1] at hsplit
  let g1 : (Fin q → ℂ) → (Fin q → ℂ) := fun w ↦ star w
  let g2 : (Fin (N - q) → ℂ) → ℝ := fun u ↦ Real.sqrt (star u ⬝ᵥ u).re
  have hg1 : Measurable g1 := by fun_prop
  have hg2 : Measurable g2 := Real.continuous_sqrt.measurable.comp (by fun_prop)
  have hmap_prod := congrArg (Measure.map (Prod.map g1 g2)) hsplit
  rw [Measure.map_map (hg1.prodMap hg2) (by fun_prop),
    ← Measure.map_prod_map _ _ hg1 hg2] at hmap_prod
  have h1 : (properComplexGaussianMeasure (0 : Fin q → ℂ) 1).map g1 =
      properComplexGaussianMeasure (0 : Fin q → ℂ) 1 := properComplexGaussianMeasure_star (Fin q)
  have h2 : (properComplexGaussianMeasure (0 : Fin (N - q) → ℂ) 1).map g2 =
      (gammaMeasure ((N - q : ℕ) : ℝ) 1).map Real.sqrt := by
    have hcard : 0 < Fintype.card (Fin (N - q)) := by simp; omega
    have hcomp2 : g2 = Real.sqrt ∘ (fun u : Fin (N - q) → ℂ ↦ (star u ⬝ᵥ u).re) := rfl
    rw [hcomp2, ← Measure.map_map Real.continuous_sqrt.measurable (by fun_prop),
      map_re_dotProduct_self_properComplexGaussianMeasure_one hcard, Fintype.card_fin]
  rwa [h1, h2] at hmap_prod

private lemma isHermitian_half_add_conjTranspose {q : ℕ} (W : Matrix (Fin q) (Fin q) ℂ) :
    IsSelfAdjoint (((2⁻¹ : ℝ) : ℂ) • (W + Wᴴ)) :=
  Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal, star_add, Complex.conj_conj, add_comm]

private def symProjMat (q : ℕ) (W : Matrix (Fin q) (Fin q) ℂ) : HermitianMat q :=
  ⟨((2⁻¹ : ℝ) : ℂ) • (W + Wᴴ), isHermitian_half_add_conjTranspose W⟩

private lemma measurable_conjTranspose_mul {N q : ℕ} :
    Measurable (fun Z : Matrix (Fin N) (Fin q) ℂ ↦ Zᴴ * Z) :=
  ((continuous_id : Continuous fun Z : Matrix (Fin N) (Fin q) ℂ ↦
    Z).matrix_conjTranspose.matrix_mul continuous_id).measurable

private lemma measurable_symProjMat (q : ℕ) : Measurable (symProjMat q) :=
  Measurable.subtype_mk (((continuous_id : Continuous fun W :
    Matrix (Fin q) (Fin q) ℂ ↦ W).add continuous_id.matrix_conjTranspose).const_smul
    ((2⁻¹ : ℝ) : ℂ)).measurable

private lemma symProjMat_eq_of_hermitian {q : ℕ} {W : Matrix (Fin q) (Fin q) ℂ}
    (hW : Wᴴ = W) : (symProjMat q W).1 = W := by
  change ((2⁻¹ : ℝ) : ℂ) • (W + Wᴴ) = W
  rw [hW, ← two_smul ℂ W, smul_smul]
  norm_num

/-- **Complex Bartlett Theorem**: for `q ≤ N`, the Gram matrix `Zᴴ * Z` under
`Z ~ stdComplexGaussianMatrix N q` equals the pushforward of `bartlettCoordMeasure N q` under
`x ↦ (hermTriGram q x).1`. -/
theorem map_conjTranspose_mul_stdComplexGaussianMatrix {N q : ℕ} (hqN : q ≤ N) :
    (stdComplexGaussianMatrix N q).map (fun Z : Matrix (Fin N) (Fin q) ℂ ↦ Zᴴ * Z) =
      (bartlettCoordMeasure N q).map (fun x ↦ (hermTriGram q x).1) := by
  induction q with
  | zero =>
    have := isProbabilityMeasure_stdComplexGaussianMatrix N 0
    have := isProbabilityMeasure_bartlettCoordMeasure hqN
    have hL : IsProbabilityMeasure
        ((stdComplexGaussianMatrix N 0).map (fun Z : Matrix (Fin N) (Fin 0) ℂ ↦ Zᴴ * Z)) :=
      inferInstance
    have hR : IsProbabilityMeasure
        ((bartlettCoordMeasure N 0).map (fun x : HermTriCoord 0 ↦ (hermTriGram 0 x).1)) :=
      inferInstance
    ext S _
    rcases Set.eq_empty_or_nonempty S with rfl | ⟨w, hw⟩
    · simp
    · have hSu : S = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ (Subsingleton.elim y w) ▸ hw
      rw [hSu, measure_univ, measure_univ]
  | succ q ih =>
    have hq_le : q ≤ N := by omega
    have ihq := ih hq_le
    have := isProbabilityMeasure_bartlettDiagCoord hq_le
    have := isProbabilityMeasure_bartlettCoordMeasure hq_le
    have hnq_pos : 0 < ((N - q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - q)
    have := isProbabilityMeasure_gammaMeasure hnq_pos one_pos
    let νz : Measure (Fin N → ℂ) := properComplexGaussianMeasure (0 : Fin N → ℂ) 1
    let νl : Measure (Fin q → ℂ) := properComplexGaussianMeasure (0 : Fin q → ℂ) 1
    let νr : Measure ℝ := (gammaMeasure ((N - q : ℕ) : ℝ) 1).map Real.sqrt
    have : IsProbabilityMeasure νr := inferInstance
    ext S hS
    have hmeas_conj : Measurable (fun Z : Matrix (Fin N) (Fin (q + 1)) ℂ ↦ Zᴴ * Z) :=
      measurable_conjTranspose_mul
    have hmeas_gram : Measurable (fun x : HermTriCoord (q + 1) ↦ (hermTriGram (q + 1) x).1) :=
      measurable_subtype_coe.comp (measurable_hermTriGram (q + 1))
    rw [Measure.map_apply hmeas_conj hS, Measure.map_apply hmeas_gram hS]
    have hsplit := map_splitLastCol_stdComplexGaussianMatrix N q
    let splitCol : Matrix (Fin N) (Fin (q + 1)) ℂ → Matrix (Fin N) (Fin q) ℂ × (Fin N → ℂ) :=
      fun Z ↦ (Matrix.of fun r (j : Fin q) ↦ Z r j.castSucc, fun r ↦ Z r (Fin.last q))
    have hsplit_m : Measurable splitCol :=
      (Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply).prodMk
        (Measurable.of_eval fun _ ↦ Matrix.measurable_apply)
    have hpre_split : (fun Z : Matrix (Fin N) (Fin (q + 1)) ℂ ↦ Zᴴ * Z) ⁻¹' S =
        splitCol ⁻¹' ((fun p : Matrix (Fin N) (Fin q) ℂ × (Fin N → ℂ) ↦
          (mergeLastCol p)ᴴ * mergeLastCol p) ⁻¹' S) := by
      ext Z; simp [splitCol, mergeLastCol_splitLastCol]
    have hset_Z : MeasurableSet ((fun p : Matrix (Fin N) (Fin q) ℂ × (Fin N → ℂ) ↦
        (mergeLastCol p)ᴴ * mergeLastCol p) ⁻¹' S) :=
      hS.preimage (measurable_conjTranspose_mul.comp measurable_mergeLastCol)
    rw [hpre_split, ← Measure.map_apply hsplit_m hset_Z, hsplit, Measure.prod_apply hset_Z]
    let T_x : Set (HermTriCoord q × (Fin q → ℂ) × ℝ) :=
      (fun p ↦ (hermTriGram (q + 1) (appendHermTriCoord q p)).1) ⁻¹' S
    have hT_x : MeasurableSet T_x :=
      hS.preimage (hmeas_gram.comp (measurable_appendHermTriCoord q))
    let g : HermTriCoord q → ℝ≥0∞ := fun x₀ ↦ (νl.prod νr) (Prod.mk x₀ ⁻¹' T_x)
    have hg_meas : Measurable g := measurable_measure_prodMk_left hT_x
    have hae_Z₀ : ∀ᵐ Z₀ ∂stdComplexGaussianMatrix N q, IsUnit (Z₀ᴴ * Z₀).det :=
      ae_isUnit_det_conjTranspose_mul_stdComplexGaussianMatrix hq_le
    have hae_inner :
        (fun Z₀ : Matrix (Fin N) (Fin q) ℂ ↦
          νz (Prod.mk Z₀ ⁻¹' ((fun p ↦ (mergeLastCol p)ᴴ * mergeLastCol p) ⁻¹' S)))
        =ᵐ[stdComplexGaussianMatrix N q]
        fun Z₀ ↦ g (choleskyLower q (symProjMat q (Z₀ᴴ * Z₀))) := by
      filter_upwards [hae_Z₀] with Z₀ hZ₀
      let H₀ := symProjMat q (Z₀ᴴ * Z₀)
      have hH₀_eq : H₀.1 = Z₀ᴴ * Z₀ :=
        symProjMat_eq_of_hermitian
          (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose])
      have hH₀_pd : H₀.1.PosDef := by
        rw [hH₀_eq]
        exact (Matrix.posSemidef_conjTranspose_mul_self Z₀).posDef_iff_det_ne_zero.mpr hZ₀.ne_zero
      let x₀ := choleskyLower q H₀
      have hx₀ : ∀ i : Fin q, 0 < x₀.1 i :=
        mem_posDiagTriRegion.mp (choleskyLower_mem_posDiagTriRegion hH₀_pd)
      have hGram : (hermTriGram q x₀).1 = Z₀ᴴ * Z₀ := by
        simpa [x₀, hH₀_eq] using congrArg Subtype.val (hermTriGram_choleskyLower hH₀_pd)
      let L₀ := hermTriMatrix q x₀
      have hL₀h_det : IsUnit (L₀ᴴ).det := by
        rw [Matrix.det_conjTranspose, det_hermTriMatrix, isUnit_iff_ne_zero, star_ne_zero,
          Finset.prod_ne_zero_iff]
        exact fun i _ ↦ Complex.ofReal_ne_zero.mpr (hx₀ i).ne'
      let Q₀ : Matrix (Fin N) (Fin q) ℂ := Z₀ * (L₀ᴴ)⁻¹
      have hQL : Q₀ * L₀ᴴ = Z₀ := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL₀h_det, Matrix.mul_one]
      have hQQ : Q₀ᴴ * Q₀ = 1 := by
        have hL₀_det : IsUnit L₀.det := by
          rw [det_hermTriMatrix, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
          exact fun i _ ↦ Complex.ofReal_ne_zero.mpr (hx₀ i).ne'
        have hLinv_h : ((L₀ᴴ)⁻¹)ᴴ = L₀⁻¹ := by
          rw [← Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
        have hL₀_prod : L₀ * L₀ᴴ = Z₀ᴴ * Z₀ := by simpa [coe_hermTriGram, L₀] using hGram
        calc Q₀ᴴ * Q₀ = L₀⁻¹ * (Z₀ᴴ * Z₀) * (L₀ᴴ)⁻¹ := by
              simp only [Q₀, Matrix.conjTranspose_mul, hLinv_h, Matrix.mul_assoc]
          _ = (L₀⁻¹ * L₀) * (L₀ᴴ * (L₀ᴴ)⁻¹) := by
              rw [← hL₀_prod]; simp only [Matrix.mul_assoc]
          _ = 1 := by
              rw [Matrix.nonsing_inv_mul _ hL₀_det, Matrix.mul_nonsing_inv _ hL₀h_det,
                Matrix.mul_one]
      obtain ⟨U, hUU, hUQ, hU⟩ := exists_complement_isometry hq_le hQQ
      let φ : (Fin N → ℂ) → (Fin q → ℂ) × ℝ := fun z ↦
        (star (Q₀ᴴ *ᵥ z), Real.sqrt (star (U *ᵥ z) ⬝ᵥ (U *ᵥ z)).re)
      have hφ_m : Measurable φ :=
        (by fun_prop : Measurable fun z ↦ star (Q₀ᴴ *ᵥ z)).prodMk
          (Real.continuous_sqrt.measurable.comp (by fun_prop))
      have hpre_φ : Prod.mk Z₀ ⁻¹' ((fun p ↦ (mergeLastCol p)ᴴ * mergeLastCol p) ⁻¹' S) =
          φ ⁻¹' (Prod.mk x₀ ⁻¹' T_x) := by
        ext z; simp only [Set.mem_preimage, T_x, φ]
        rw [hermTriGram_appendHermTriCoord hGram hQL hU z]
      have hT_slice : MeasurableSet (Prod.mk x₀ ⁻¹' T_x) := hT_x.preimage measurable_prodMk_left
      rw [hpre_φ, ← Measure.map_apply hφ_m hT_slice,
        map_projComplement_properComplexGaussianMeasure hqN hQQ hUU hUQ]
    have hcomp_W :
        (fun Z₀ : Matrix (Fin N) (Fin q) ℂ ↦ g (choleskyLower q (symProjMat q (Z₀ᴴ * Z₀)))) =
          (fun W : Matrix (Fin q) (Fin q) ℂ ↦ g (choleskyLower q (symProjMat q W))) ∘
            fun Z₀ ↦ Z₀ᴴ * Z₀ := rfl
    have hg_chol_m : Measurable (fun W : Matrix (Fin q) (Fin q) ℂ ↦
        g (choleskyLower q (symProjMat q W))) :=
      hg_meas.comp ((measurable_choleskyLower q).comp (measurable_symProjMat q))
    have hcomp_x :
        (fun x₀ : HermTriCoord q ↦ g (choleskyLower q (symProjMat q (hermTriGram q x₀).1)))
          =ᵐ[bartlettCoordMeasure N q] g := by
      filter_upwards [ae_mem_posDiagTriRegion_bartlettCoordMeasure hq_le] with x₀ hx₀
      have hH_eq : symProjMat q (hermTriGram q x₀).1 = hermTriGram q x₀ :=
        Subtype.ext (symProjMat_eq_of_hermitian
          (Matrix.isHermitian_iff_isSelfAdjoint.mpr (hermTriGram q x₀).2).eq)
      rw [hH_eq, choleskyLower_hermTriGram hx₀]
    have hmap1 :
        ∫⁻ Z₀ : Matrix (Fin N) (Fin q) ℂ,
            (fun W : Matrix (Fin q) (Fin q) ℂ ↦ g (choleskyLower q (symProjMat q W)))
              (Z₀ᴴ * Z₀) ∂(stdComplexGaussianMatrix N q) =
          ∫⁻ W : Matrix (Fin q) (Fin q) ℂ,
            g (choleskyLower q (symProjMat q W))
            ∂((stdComplexGaussianMatrix N q).map (fun Z₀ ↦ Z₀ᴴ * Z₀)) :=
      (lintegral_map hg_chol_m measurable_conjTranspose_mul).symm
    have hm_g : Measurable (fun x₀ : HermTriCoord q ↦ (hermTriGram q x₀).1) :=
      measurable_subtype_coe.comp (measurable_hermTriGram q)
    rw [lintegral_congr_ae hae_inner, hcomp_W]
    change ∫⁻ Z₀ : Matrix (Fin N) (Fin q) ℂ,
        (fun W ↦ g (choleskyLower q (symProjMat q W))) (Z₀ᴴ * Z₀)
        ∂(stdComplexGaussianMatrix N q) = _
    rw [hmap1, ihq, lintegral_map hg_chol_m hm_g, lintegral_congr_ae hcomp_x,
      ← Measure.prod_apply hT_x]
    change ((bartlettCoordMeasure N q).prod (νl.prod νr))
        (appendHermTriCoord q ⁻¹' ((fun x ↦ (hermTriGram (q + 1) x).1) ⁻¹' S)) = _
    rw [← Measure.map_apply (measurable_appendHermTriCoord q) (hS.preimage hmeas_gram),
      bartlettCoordMeasure_succ hqN]

/-- **Cone-to-Wishart pushforward equivalence**: for `M ≤ N` and `0 < lamDiag i`, the matrix
pushforward of `laguerreConeMeasure N M lamDiag` onto `Matrix (Fin M) (Fin M) ℂ` equals
`Γ_M^ℂ(N) · (∏ i, λ_i)^{-N}` times the law of `C * (Zᴴ * Z) * Cᴴ` under
`Z ~ stdComplexGaussianMatrix N M`, where `C = scaleDiagMatrix lamDiag`. -/
theorem map_val_laguerreConeMeasure_eq_smul_map_wishart {N M : ℕ} (hMN : M ≤ N)
    {lamDiag : Fin M → ℝ} (hlam : ∀ i : Fin M, 0 < lamDiag i) :
    (laguerreConeMeasure N M lamDiag).map Subtype.val =
      ENNReal.ofReal (complexMultivariateGamma M (N : ℝ) *
          (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ))) •
        ((stdComplexGaussianMatrix N M).map
          fun Z : Matrix (Fin N) (Fin M) ℂ ↦
            scaleDiagMatrix lamDiag * (Zᴴ * Z) * (scaleDiagMatrix lamDiag)ᴴ) := by
  have hmeas_scale : Measurable (fun W : Matrix (Fin M) (Fin M) ℂ ↦
      scaleDiagMatrix lamDiag * W * (scaleDiagMatrix lamDiag)ᴴ) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  have hmeas_gram : Measurable (fun x : HermTriCoord M ↦ (hermTriGram M x).1) :=
    measurable_subtype_coe.comp (measurable_hermTriGram M)
  have hcomp_s :
      (fun x : HermTriCoord M ↦ hermTriGram M (scaleHermTri lamDiag x)) =
        hermTriGram M ∘ scaleHermTri lamDiag := rfl
  rw [laguerreConeMeasure_eq_smul_map_bartlett hMN hlam,
    Measure.map_smul _ measurable_subtype_coe.aemeasurable, hcomp_s,
    Measure.map_map measurable_subtype_coe
      ((measurable_hermTriGram M).comp (measurable_scaleHermTri lamDiag))]
  congr 1
  have hrew : (Subtype.val : HermitianMat M → Matrix (Fin M) (Fin M) ℂ) ∘
        hermTriGram M ∘ scaleHermTri lamDiag =
      (fun W : Matrix (Fin M) (Fin M) ℂ ↦
        scaleDiagMatrix lamDiag * W * (scaleDiagMatrix lamDiag)ᴴ) ∘
        fun x ↦ (hermTriGram M x).1 := funext fun x ↦ hermTriGram_scaleHermTri lamDiag x
  rw [hrew, ← Measure.map_map hmeas_scale hmeas_gram,
    ← map_conjTranspose_mul_stdComplexGaussianMatrix hMN,
    Measure.map_map hmeas_scale measurable_conjTranspose_mul]
  rfl

end ComplexBartlett

end Papers.arxiv_2212_10952
