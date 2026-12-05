module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrine O Bangsgaard, Genoveva Burca,
   Evelina Ametova, Martin S Andersen, Jakob S Jørgensen, "Low-rank flat-field correction for
   artifact reduction in spectral computed tomography", arXiv:2203.01637,
   https://arxiv.org/abs/2203.01637. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous and Discrete Spectral CT Forward Models

This module formalizes the continuous and discretized forward models of spectral computed
tomography (CT) from Section 2 (Methods) of Bangsgaard et al., *Low-rank flat-field
correction for artifact reduction in spectral computed tomography*.

## Main definitions

* `Papers.arxiv_2203_01637.lineSegmentIntegral`: the line integral
  `‖det - src‖ * ∫ t in (0 : ℝ)..1, μ ((1 - t) • src + t • det) E` along the segment from
  `src` to `det` at energy `E`.
* `Papers.arxiv_2203_01637.beerLambertIntensity`: the continuous Beer–Lambert intensity
  `I₀ E * Real.exp (-lineSegmentIntegral μ src det E)`.
* `Papers.arxiv_2203_01637.vecKronecker`: vector Kronecker product on product indices.
* `Papers.arxiv_2203_01637.discreteForwardModel`: the discretized spectral CT forward model
  on `Fin p × Fin r` rays.
* `Papers.arxiv_2203_01637.discreteForwardModelFlat`: the flattened `Fin (p * r)` form via
  `finProdFinEquiv`.
* `Papers.arxiv_2203_01637.piecewiseConstAttenuation` and
  `Papers.arxiv_2203_01637.raySystemMatrix`: pixel-basis attenuation field and ray-length
  system matrix bridging the continuous and discrete models.

## Main theorems

* Properties of the continuous Beer–Lambert law (`lineSegmentIntegral_swap`,
  `lineSegmentIntegral_split`, `beerLambertIntensity_split`, `neg_log_beerLambertIntensity_div`).
* Properties of the discrete forward model (`vecKronecker_eq_kronecker_col`,
  `discreteForwardModelFlat_comp_finProdFinEquiv`, `neg_log_div_discreteForwardModel`,
  `neg_log_div_discreteForwardModel_perturbed`).
* Continuous-to-discrete bridge (`lineSegmentIntegral_piecewiseConst_eq_mulVec`,
  `beerLambertIntensity_piecewiseConst_eq_discreteForwardModel`).
* Non-degenerate 2D witness (`exists_beerLambert_discrete_witness`).

## Source correspondence

* Continuous Beer–Lambert law: Section 2 (Methods), Beer–Lambert intensity equation.
* Discrete forward model and flat-field perturbation: Section 2 (Methods), conventional
  measurement model with Kronecker product.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_01637

open scoped Kronecker Matrix

/-! ### Continuous Beer–Lambert Law -/

/-- Line integral of the energy-dependent attenuation `μ (·, E)` along the straight line
segment from `src` to `det` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def lineSegmentIntegral {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) : ℝ :=
  ‖det - src‖ * ∫ t in (0 : ℝ)..1, μ ((1 - t) • src + t • det) E

/-- Definitional unfolding of `lineSegmentIntegral`. -/
theorem lineSegmentIntegral_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    lineSegmentIntegral μ src det E =
      ‖det - src‖ * ∫ t in (0 : ℝ)..1, μ ((1 - t) • src + t • det) E :=
  rfl

/-- A nonnegative spatial attenuation yields a nonnegative line segment integral. -/
theorem lineSegmentIntegral_nonneg {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) (hμ : ∀ x, 0 ≤ μ x E) :
    0 ≤ lineSegmentIntegral μ src det E :=
  mul_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ ↦ hμ _)

/-- The line segment integral over a zero-length segment vanishes. -/
@[simp]
theorem lineSegmentIntegral_self {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (src : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    lineSegmentIntegral μ src src E = 0 := by
  simp [lineSegmentIntegral]

/-- Swapping source and detector preserves the line segment integral. -/
theorem lineSegmentIntegral_swap {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    lineSegmentIntegral μ det src E = lineSegmentIntegral μ src det E := by
  rw [lineSegmentIntegral_def, lineSegmentIntegral_def, norm_sub_rev]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t ↦ μ ((1 - t) • src + t • det) E) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [sub_sub_cancel, add_comm]

/-- Additivity of the line segment integral under splitting at an interior point
`(1 - lam) • src + lam • det` for `lam ∈ Set.Icc (0 : ℝ) 1`. -/
theorem lineSegmentIntegral_split {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hf : IntervalIntegrable (fun t ↦ μ ((1 - t) • src + t • det) E) MeasureTheory.volume 0 1) :
    lineSegmentIntegral μ src det E =
      lineSegmentIntegral μ src ((1 - lam) • src + lam • det) E +
        lineSegmentIntegral μ ((1 - lam) • src + lam • det) det E := by
  let mid : EuclideanSpace ℝ (Fin d) := (1 - lam) • src + lam • det
  let f : ℝ → ℝ := fun t ↦ μ ((1 - t) • src + t • det) E
  have hmid₁ : mid - src = lam • (det - src) := by
    ext i
    simp [mid]
    ring
  have hmid₂ : det - mid = (1 - lam) • (det - src) := by
    ext i
    simp [mid]
    ring
  have hnorm₁ : ‖mid - src‖ = lam * ‖det - src‖ := by
    rw [hmid₁, norm_smul, Real.norm_of_nonneg hlam.1]
  have hnorm₂ : ‖det - mid‖ = (1 - lam) * ‖det - src‖ := by
    rw [hmid₂, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam.2)]
  have hseg₁ : (fun s : ℝ ↦ μ ((1 - s) • src + s • mid) E) = fun s ↦ f (lam * s) := by
    funext s
    refine congrArg (fun x ↦ μ x E) ?_
    ext i
    simp [mid]
    ring
  have hseg₂ : (fun s : ℝ ↦ μ ((1 - s) • mid + s • det) E) =
      fun s ↦ f ((1 - lam) * s + lam) := by
    funext s
    refine congrArg (fun x ↦ μ x E) ?_
    ext i
    simp [mid]
    ring
  have hint_parts : IntervalIntegrable f MeasureTheory.volume 0 lam ∧
      IntervalIntegrable f MeasureTheory.volume lam 1 :=
    (IntervalIntegrable.trans_iff (by simpa [Set.uIcc_of_le zero_le_one] using hlam)).mp hf
  have hint₁ : lam * ∫ s in (0 : ℝ)..1, μ ((1 - s) • src + s • mid) E =
      ∫ t in (0 : ℝ)..lam, f t := by
    rw [hseg₁]
    simpa [smul_eq_mul, mul_zero, mul_one] using
      intervalIntegral.smul_integral_comp_mul_left f lam (a := (0 : ℝ)) (b := (1 : ℝ))
  have hint₂ : (1 - lam) * ∫ s in (0 : ℝ)..1, μ ((1 - s) • mid + s • det) E =
      ∫ t in lam..1, f t := by
    rw [hseg₂]
    simpa [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using
      intervalIntegral.smul_integral_comp_mul_add f (1 - lam) lam (a := (0 : ℝ)) (b := (1 : ℝ))
  have hadd : (∫ t in (0 : ℝ)..lam, f t) + (∫ t in lam..1, f t) = ∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral.integral_add_adjacent_intervals hint_parts.1 hint_parts.2
  rw [lineSegmentIntegral_def, lineSegmentIntegral_def, lineSegmentIntegral_def]
  change ‖det - src‖ * ∫ t in (0 : ℝ)..1, f t =
    ‖mid - src‖ * (∫ s in (0 : ℝ)..1, μ ((1 - s) • src + s • mid) E) +
      ‖det - mid‖ * (∫ s in (0 : ℝ)..1, μ ((1 - s) • mid + s • det) E)
  rw [hnorm₁, hnorm₂, mul_assoc lam, mul_assoc (1 - lam), mul_left_comm lam,
    mul_left_comm (1 - lam), hint₁, hint₂, ← mul_add, hadd]

/-- Continuous Beer–Lambert intensity along the segment from `src` to `det` at energy `E`
for incident intensity `I₀` and spatial attenuation `μ`. -/
noncomputable def beerLambertIntensity {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (I₀ : ℝ → ℝ) (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) : ℝ :=
  I₀ E * Real.exp (-lineSegmentIntegral μ src det E)

/-- Definitional unfolding of `beerLambertIntensity`. -/
theorem beerLambertIntensity_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (I₀ : ℝ → ℝ) (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    beerLambertIntensity μ I₀ src det E = I₀ E * Real.exp (-lineSegmentIntegral μ src det E) :=
  rfl

/-- Swapping source and detector preserves the Beer–Lambert intensity. -/
theorem beerLambertIntensity_swap {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (I₀ : ℝ → ℝ) (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    beerLambertIntensity μ I₀ det src E = beerLambertIntensity μ I₀ src det E := by
  simp only [beerLambertIntensity_def, lineSegmentIntegral_swap]

/-- Nonnegative incident intensity produces nonnegative Beer–Lambert transmitted intensity. -/
theorem beerLambertIntensity_nonneg {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (I₀ : ℝ → ℝ) (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) (hI₀ : 0 ≤ I₀ E) :
    0 ≤ beerLambertIntensity μ I₀ src det E :=
  mul_nonneg hI₀ (Real.exp_pos _).le

/-- Positive incident intensity produces strictly positive Beer–Lambert transmitted intensity. -/
theorem beerLambertIntensity_pos {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (I₀ : ℝ → ℝ) (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) (hI₀ : 0 < I₀ E) :
    0 < beerLambertIntensity μ I₀ src det E :=
  mul_pos hI₀ (Real.exp_pos _)

/-- Under nonnegative incident intensity and nonnegative attenuation, the transmitted intensity
never exceeds the incident intensity. -/
theorem beerLambertIntensity_le_incident {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (I₀ : ℝ → ℝ) (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ)
    (hI₀ : 0 ≤ I₀ E) (hμ : ∀ x, 0 ≤ μ x E) :
    beerLambertIntensity μ I₀ src det E ≤ I₀ E := by
  rw [beerLambertIntensity_def]
  have hexp : Real.exp (-lineSegmentIntegral μ src det E) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (lineSegmentIntegral_nonneg μ src det E hμ))
  exact mul_le_of_le_one_right hI₀ hexp

/-- In an air scan (zero attenuation at energy `E`), the Beer–Lambert intensity equals the
unattenuated flat-field intensity `I₀ E`. -/
theorem beerLambertIntensity_zero_attenuation {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (I₀ : ℝ → ℝ) (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) (hμ : ∀ x, μ x E = 0) :
    beerLambertIntensity μ I₀ src det E = I₀ E := by
  simp [beerLambertIntensity_def, lineSegmentIntegral_def, hμ]

/-- Exact logarithmic sinogram inversion for the continuous Beer–Lambert law when `0 < I₀ E`. -/
theorem neg_log_beerLambertIntensity_div {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (I₀ : ℝ → ℝ) (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) (hI₀ : 0 < I₀ E) :
    -Real.log (beerLambertIntensity μ I₀ src det E / I₀ E) = lineSegmentIntegral μ src det E := by
  rw [beerLambertIntensity_def, mul_div_cancel_left₀ _ hI₀.ne', Real.log_exp, neg_neg]

/-- Multiplicative composition of Beer–Lambert attenuation along two contiguous sub-segments
splitting at `(1 - lam) • src + lam • det` for `lam ∈ Set.Icc (0 : ℝ) 1`. -/
theorem beerLambertIntensity_split {d : ℕ} (μ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (I₀ : ℝ → ℝ) (src det : EuclideanSpace ℝ (Fin d)) (E : ℝ) {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hf : IntervalIntegrable (fun t ↦ μ ((1 - t) • src + t • det) E) MeasureTheory.volume 0 1) :
    beerLambertIntensity μ I₀ src det E =
      beerLambertIntensity μ (beerLambertIntensity μ I₀ src ((1 - lam) • src + lam • det))
        ((1 - lam) • src + lam • det) det E := by
  rw [beerLambertIntensity_def, lineSegmentIntegral_split μ src det E hlam hf,
    beerLambertIntensity_def, beerLambertIntensity_def, neg_add, Real.exp_add, mul_assoc]

/-! ### Vector Kronecker Product and Discrete Forward Model -/

/-- Kronecker product of two real-valued vectors `u : α → ℝ` and `v : β → ℝ`, indexed by
`α × β`. -/
def vecKronecker {α β : Type*} (u : α → ℝ) (v : β → ℝ) : α × β → ℝ :=
  fun p ↦ u p.1 * v p.2

/-- Definitional unfolding of `vecKronecker`. -/
theorem vecKronecker_def {α β : Type*} (u : α → ℝ) (v : β → ℝ) :
    vecKronecker u v = fun p ↦ u p.1 * v p.2 :=
  rfl

/-- Componentwise evaluation of `vecKronecker`. -/
@[simp, grind =]
theorem vecKronecker_apply {α β : Type*} (u : α → ℝ) (v : β → ℝ) (p : α × β) :
    vecKronecker u v p = u p.1 * v p.2 :=
  rfl

/-- Identification of `vecKronecker` with the entry of the matrix Kronecker product of the
corresponding single-column matrices `Matrix.replicateCol Unit u` and
`Matrix.replicateCol Unit v`. -/
theorem vecKronecker_eq_kronecker_col {α β : Type*} (u : α → ℝ) (v : β → ℝ) (p : α × β) :
    vecKronecker u v p =
      (Matrix.replicateCol Unit u ⊗ₖ Matrix.replicateCol Unit v) p ((), ()) :=
  rfl

/-- Discrete spectral CT forward model on `Fin p × Fin r` (with `p` projection angles and `r`
detector elements) for system matrix `A`, flat-field vector `Z`, and pixel attenuation `X`. -/
noncomputable def discreteForwardModel {r p n : ℕ}
    (A : Matrix (Fin p × Fin r) (Fin n) ℝ) (Z : Fin r → ℝ) (X : Fin n → ℝ) :
    Fin p × Fin r → ℝ :=
  Matrix.diagonal (vecKronecker (fun _ : Fin p ↦ (1 : ℝ)) Z) *ᵥ
    (fun ij ↦ Real.exp (-(A *ᵥ X) ij))

/-- Definitional unfolding of `discreteForwardModel`. -/
theorem discreteForwardModel_def {r p n : ℕ}
    (A : Matrix (Fin p × Fin r) (Fin n) ℝ) (Z : Fin r → ℝ) (X : Fin n → ℝ) :
    discreteForwardModel A Z X =
      Matrix.diagonal (vecKronecker (fun _ : Fin p ↦ (1 : ℝ)) Z) *ᵥ
        (fun ij ↦ Real.exp (-(A *ᵥ X) ij)) :=
  rfl

/-- Entrywise evaluation of `discreteForwardModel`. -/
@[simp, grind =]
theorem discreteForwardModel_apply {r p n : ℕ}
    (A : Matrix (Fin p × Fin r) (Fin n) ℝ) (Z : Fin r → ℝ) (X : Fin n → ℝ)
    (ij : Fin p × Fin r) :
    discreteForwardModel A Z X ij = Z ij.2 * Real.exp (-(A *ᵥ X) ij) := by
  rw [discreteForwardModel_def, Matrix.mulVec_diagonal, vecKronecker_apply, one_mul]

/-- Flattened discrete spectral CT forward model indexed by `Fin (p * r)` via
`finProdFinEquiv`. -/
noncomputable def discreteForwardModelFlat {r p n : ℕ}
    (A : Matrix (Fin (p * r)) (Fin n) ℝ) (Z : Fin r → ℝ) (X : Fin n → ℝ) :
    Fin (p * r) → ℝ :=
  Matrix.diagonal
      (fun k ↦ vecKronecker (fun _ : Fin p ↦ (1 : ℝ)) Z (finProdFinEquiv.symm k)) *ᵥ
    (fun k ↦ Real.exp (-(A *ᵥ X) k))

/-- Definitional unfolding of `discreteForwardModelFlat`. -/
theorem discreteForwardModelFlat_def {r p n : ℕ}
    (A : Matrix (Fin (p * r)) (Fin n) ℝ) (Z : Fin r → ℝ) (X : Fin n → ℝ) :
    discreteForwardModelFlat A Z X =
      Matrix.diagonal
          (fun k ↦ vecKronecker (fun _ : Fin p ↦ (1 : ℝ)) Z (finProdFinEquiv.symm k)) *ᵥ
        (fun k ↦ Real.exp (-(A *ᵥ X) k)) :=
  rfl

/-- Entrywise evaluation of `discreteForwardModelFlat`. -/
@[simp, grind =]
theorem discreteForwardModelFlat_apply {r p n : ℕ}
    (A : Matrix (Fin (p * r)) (Fin n) ℝ) (Z : Fin r → ℝ) (X : Fin n → ℝ)
    (k : Fin (p * r)) :
    discreteForwardModelFlat A Z X k =
      Z (finProdFinEquiv.symm k).2 * Real.exp (-(A *ᵥ X) k) := by
  rw [discreteForwardModelFlat_def, Matrix.mulVec_diagonal, vecKronecker_apply, one_mul]

/-- Exact compatibility between `discreteForwardModelFlat` and `discreteForwardModel` under
`finProdFinEquiv`. -/
theorem discreteForwardModelFlat_comp_finProdFinEquiv {r p n : ℕ}
    (A : Matrix (Fin (p * r)) (Fin n) ℝ) (Z : Fin r → ℝ) (X : Fin n → ℝ) :
    discreteForwardModelFlat A Z X ∘ finProdFinEquiv =
      discreteForwardModel (A.submatrix finProdFinEquiv id) Z X := by
  ext ij
  simp [Function.comp_apply, Matrix.mulVec, dotProduct]

/-- Exact inverse-direction compatibility for a `Fin p × Fin r`-indexed system matrix
lifted to `Fin (p * r)` via `finProdFinEquiv.symm`. -/
theorem discreteForwardModelFlat_submatrix_symm {r p n : ℕ}
    (A : Matrix (Fin p × Fin r) (Fin n) ℝ) (Z : Fin r → ℝ) (X : Fin n → ℝ)
    (k : Fin (p * r)) :
    discreteForwardModelFlat (A.submatrix finProdFinEquiv.symm id) Z X k =
      discreteForwardModel A Z X (finProdFinEquiv.symm k) := by
  simp [Matrix.mulVec, dotProduct]

/-- With zero object attenuation (`X = 0`), the discrete forward model equals the replicated
flat-field vector `vecKronecker (fun _ ↦ 1) Z`. -/
theorem discreteForwardModel_zero_attenuation {r p n : ℕ}
    (A : Matrix (Fin p × Fin r) (Fin n) ℝ) (Z : Fin r → ℝ) :
    discreteForwardModel A Z 0 = vecKronecker (fun _ : Fin p ↦ (1 : ℝ)) Z := by
  ext ij
  simp

/-- Strictly positive flat-field intensities produce strictly positive discrete measurements. -/
theorem discreteForwardModel_pos {r p n : ℕ}
    (A : Matrix (Fin p × Fin r) (Fin n) ℝ) (Z : Fin r → ℝ) (X : Fin n → ℝ)
    (hZ : ∀ i, 0 < Z i) (ij : Fin p × Fin r) :
    0 < discreteForwardModel A Z X ij := by
  rw [discreteForwardModel_apply]
  exact mul_pos (hZ ij.2) (Real.exp_pos _)

/-- Exact log-sinogram inversion when every detector element has positive flat-field intensity. -/
theorem neg_log_div_discreteForwardModel {r p n : ℕ}
    (A : Matrix (Fin p × Fin r) (Fin n) ℝ) (Z : Fin r → ℝ) (X : Fin n → ℝ)
    (hZ : ∀ i, 0 < Z i) (j : Fin p) (i : Fin r) :
    -Real.log (discreteForwardModel A Z X (j, i) / Z i) = (A *ᵥ X) (j, i) := by
  rw [discreteForwardModel_apply, mul_div_cancel_left₀ _ (hZ i).ne', Real.log_exp, neg_neg]

/-- When the true flat-field intensity `Z i` is replaced by a perturbed positive estimate
`Zhat i`, the log-sinogram picks up the angle-independent additive error `Real.log (Zhat i / Z i)`,
which manifests as ring artifacts in reconstructed slices. -/
theorem neg_log_div_discreteForwardModel_perturbed {r p n : ℕ}
    (A : Matrix (Fin p × Fin r) (Fin n) ℝ) (Z Zhat : Fin r → ℝ) (X : Fin n → ℝ)
    (j : Fin p) (i : Fin r) (hZ : 0 < Z i) (hZhat : 0 < Zhat i) :
    -Real.log (discreteForwardModel A Z X (j, i) / Zhat i) =
      (A *ᵥ X) (j, i) + Real.log (Zhat i / Z i) := by
  rw [discreteForwardModel_apply, mul_div_right_comm]
  rw [Real.log_mul (div_pos hZ hZhat).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlog : -Real.log (Z i / Zhat i) = Real.log (Zhat i / Z i) := by
    rw [Real.log_div hZ.ne' hZhat.ne', Real.log_div hZhat.ne' hZ.ne']
    ring
  linarith

/-! ### Continuous-to-Discrete Piecewise-Constant Discretization Bridge -/

/-- Energy-dependent spatial attenuation field built from `n` pixel indicator sets `Ω c` with
attenuation coefficients `X E c`. -/
noncomputable def piecewiseConstAttenuation {d n : ℕ}
    (Ω : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (X : ℝ → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (E : ℝ) : ℝ :=
  ∑ c : Fin n, X E c * (Ω c).indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `piecewiseConstAttenuation`. -/
theorem piecewiseConstAttenuation_def {d n : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (X : ℝ → Fin n → ℝ) :
    piecewiseConstAttenuation Ω X =
      fun x E ↦ ∑ c : Fin n, X E c * (Ω c).indicator (fun _ ↦ (1 : ℝ)) x :=
  rfl

/-- Pointwise evaluation of `piecewiseConstAttenuation`. -/
@[simp, grind =]
theorem piecewiseConstAttenuation_apply {d n : ℕ} (Ω : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (X : ℝ → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (E : ℝ) :
    piecewiseConstAttenuation Ω X x E =
      ∑ c : Fin n, X E c * (Ω c).indicator (fun _ ↦ (1 : ℝ)) x :=
  rfl

/-- Discretized ray-length system matrix whose `(ij, c)` entry is the chord length of ray
`(src ij, det ij)` through pixel set `Ω c`. -/
noncomputable def raySystemMatrix {d p r n : ℕ}
    (Ω : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (src det : Fin p × Fin r → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin p × Fin r) (Fin n) ℝ :=
  Matrix.of fun ij c ↦
    lineSegmentIntegral (fun x _ ↦ (Ω c).indicator (fun _ ↦ (1 : ℝ)) x) (src ij) (det ij) 0

/-- Definitional unfolding of `raySystemMatrix`. -/
theorem raySystemMatrix_def {d p r n : ℕ}
    (Ω : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (src det : Fin p × Fin r → EuclideanSpace ℝ (Fin d)) :
    raySystemMatrix Ω src det =
      Matrix.of fun ij c ↦
        lineSegmentIntegral (fun x _ ↦ (Ω c).indicator (fun _ ↦ (1 : ℝ)) x) (src ij) (det ij) 0 :=
  rfl

/-- Entrywise evaluation of `raySystemMatrix`. -/
@[simp, grind =]
theorem raySystemMatrix_apply {d p r n : ℕ}
    (Ω : Fin n → Set (EuclideanSpace ℝ (Fin d)))
    (src det : Fin p × Fin r → EuclideanSpace ℝ (Fin d))
    (ij : Fin p × Fin r) (c : Fin n) :
    raySystemMatrix Ω src det ij c =
      lineSegmentIntegral (fun x _ ↦ (Ω c).indicator (fun _ ↦ (1 : ℝ)) x) (src ij) (det ij) 0 :=
  rfl

/-- The continuous line integral of a piecewise-constant attenuation field equals the system
matrix-vector product `(A *ᵥ X E) ij`. -/
theorem lineSegmentIntegral_piecewiseConst_eq_mulVec {d p r n : ℕ}
    (Ω : Fin n → Set (EuclideanSpace ℝ (Fin d))) (X : ℝ → Fin n → ℝ)
    (src det : Fin p × Fin r → EuclideanSpace ℝ (Fin d))
    (E : ℝ) (ij : Fin p × Fin r)
    (hint : ∀ c : Fin n, IntervalIntegrable
      (fun t ↦ (Ω c).indicator (fun _ ↦ (1 : ℝ)) ((1 - t) • src ij + t • det ij))
      MeasureTheory.volume 0 1) :
    lineSegmentIntegral (piecewiseConstAttenuation Ω X) (src ij) (det ij) E =
      (raySystemMatrix Ω src det *ᵥ X E) ij := by
  rw [lineSegmentIntegral_def]
  simp only [piecewiseConstAttenuation_apply]
  have hsum :
      ∫ t in (0 : ℝ)..1,
        ∑ c : Fin n, X E c * (Ω c).indicator (fun _ ↦ (1 : ℝ)) ((1 - t) • src ij + t • det ij) =
      ∑ c : Fin n,
        ∫ t in (0 : ℝ)..1,
          X E c * (Ω c).indicator (fun _ ↦ (1 : ℝ)) ((1 - t) • src ij + t • det ij) :=
    intervalIntegral.integral_finsetSum fun c _ ↦ (hint c).const_mul (X E c)
  rw [hsum, Finset.mul_sum]
  simp only [intervalIntegral.integral_const_mul, Matrix.mulVec, dotProduct, raySystemMatrix_apply,
    lineSegmentIntegral_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Exact equivalence between the continuous Beer–Lambert intensity of a piecewise-constant
attenuation field and the discrete spectral CT forward model. -/
theorem beerLambertIntensity_piecewiseConst_eq_discreteForwardModel {d p r n : ℕ}
    (Ω : Fin n → Set (EuclideanSpace ℝ (Fin d))) (X : ℝ → Fin n → ℝ) (I₀ : Fin r → ℝ → ℝ)
    (src det : Fin p × Fin r → EuclideanSpace ℝ (Fin d)) (E : ℝ)
    (hint : ∀ (ij : Fin p × Fin r) (c : Fin n), IntervalIntegrable
      (fun t ↦ (Ω c).indicator (fun _ ↦ (1 : ℝ)) ((1 - t) • src ij + t • det ij))
      MeasureTheory.volume 0 1) :
    (fun ij ↦ beerLambertIntensity (piecewiseConstAttenuation Ω X)
        (I₀ ij.2) (src ij) (det ij) E) =
      discreteForwardModel (raySystemMatrix Ω src det) (fun i ↦ I₀ i E) (X E) := by
  ext ij
  rw [beerLambertIntensity_def, discreteForwardModel_apply,
    lineSegmentIntegral_piecewiseConst_eq_mulVec Ω X src det E ij (hint ij)]

/-! ### Intended-Domain Witness -/

private lemma intervalIntegrable_indicator_Icc_one (a b : ℝ) :
    IntervalIntegrable ((Set.Icc a b).indicator (fun _ : ℝ ↦ (1 : ℝ)))
      MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (MeasureTheory.integrableOn_const
    (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc

private lemma integral_indicator_Icc_one_of_subset {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    ∫ t in (0 : ℝ)..1, (Set.Icc a b).indicator (fun _ : ℝ ↦ (1 : ℝ)) t = b - a := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.setIntegral_indicator measurableSet_Icc]
  have hsub : Set.Ioc (0 : ℝ) 1 ∩ Set.Icc a b = Set.Icc a b :=
    Set.inter_eq_right.mpr fun x hx ↦ ⟨ha.trans_le hx.1, hx.2.trans hb⟩
  rw [hsub, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le hab]

/-- Non-degenerate 2D parallel-beam CT witness in `EuclideanSpace ℝ (Fin 2)` with two disjoint
non-empty unit squares, positive attenuation `X = ![2, 3]`, explicit horizontal and diagonal rays,
distinct positive detector intensities `Z = ![5, 7]`, and noisy estimate `Zhat = ![6, 7]` producing
a strictly nonzero angle-invariant sinogram error `Real.log (6 / 5)`. -/
theorem exists_beerLambert_discrete_witness :
    ∃ (Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)))
      (X : Fin 2 → ℝ)
      (src det : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2))
      (Z Zhat : Fin 2 → ℝ),
      Disjoint (Ω 0) (Ω 1) ∧ (Ω 0).Nonempty ∧ (Ω 1).Nonempty ∧
      X = ![2, 3] ∧ Z = ![5, 7] ∧ Zhat = ![6, 7] ∧
      (∀ c, 0 < X c) ∧ (∀ i, 0 < Z i) ∧ (∀ i, 0 < Zhat i) ∧ Z 0 ≠ Z 1 ∧
      0 < raySystemMatrix Ω src det (0, 0) 0 ∧
      (∀ (E : ℝ) (ij : Fin 2 × Fin 2),
        beerLambertIntensity (piecewiseConstAttenuation Ω (fun _ ↦ X))
            (fun _ ↦ Z ij.2) (src ij) (det ij) E =
          discreteForwardModel (raySystemMatrix Ω src det) Z X ij) ∧
      (∀ j : Fin 2,
        -Real.log (discreteForwardModel (raySystemMatrix Ω src det) Z X (j, 0) / Zhat 0) =
          (raySystemMatrix Ω src det *ᵥ X) (j, 0) + Real.log (6 / 5)) ∧
      Real.log (6 / 5) ≠ 0 := by
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
  let Ω₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Icc (2 : ℝ) 3 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
  let Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![Ω₀, Ω₁]
  let X : Fin 2 → ℝ := ![2, 3]
  let Z : Fin 2 → ℝ := ![5, 7]
  let Zhat : Fin 2 → ℝ := ![6, 7]
  let src : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2)
    | (0, 0) => !₂[-1, 1 / 2]
    | (0, 1) => !₂[-1, 2]
    | (1, 0) => !₂[0, 0]
    | (1, 1) => !₂[2, 0]
  let det : Fin 2 × Fin 2 → EuclideanSpace ℝ (Fin 2)
    | (0, 0) => !₂[4, 1 / 2]
    | (0, 1) => !₂[4, 2]
    | (1, 0) => !₂[1, 1]
    | (1, 1) => !₂[3, 1]
  have hdisj : Disjoint (Ω 0) (Ω 1) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    have h0 : x 0 ≤ 1 := hx0.1.2
    have h1 : 2 ≤ x 0 := hx1.1.1
    linarith
  have hne0 : (Ω 0).Nonempty := ⟨!₂[1 / 2, 1 / 2], by
    simp only [Ω, Matrix.cons_val_zero, Ω₀, Set.mem_ofPred_eq, Set.mem_Icc, Matrix.cons_val_one]
    norm_num⟩
  have hne1 : (Ω 1).Nonempty := ⟨!₂[5 / 2, 1 / 2], by
    simp only [Ω, Matrix.cons_val_one, Matrix.cons_val_zero, Ω₁, Set.mem_ofPred_eq, Set.mem_Icc]
    norm_num⟩
  have hXpos : ∀ c, 0 < X c := by
    intro c
    fin_cases c <;> norm_num [X]
  have hZpos : ∀ i, 0 < Z i := by
    intro i
    fin_cases i <;> norm_num [Z]
  have hZhatpos : ∀ i, 0 < Zhat i := by
    intro i
    fin_cases i <;> norm_num [Zhat]
  have hZne : Z 0 ≠ Z 1 := by norm_num [Z]
  have h00_0 :
      (fun t : ℝ ↦ (Ω 0).indicator (fun _ ↦ (1 : ℝ)) ((1 - t) • src (0, 0) + t • det (0, 0))) =
        (Set.Icc (1 / 5 : ℝ) (2 / 5)).indicator (fun _ ↦ (1 : ℝ)) := by
    funext t
    have hmem :
        ((1 - t) • src (0, 0) + t • det (0, 0)) ∈ Ω 0 ↔ t ∈ Set.Icc (1 / 5 : ℝ) (2 / 5) := by
      simp only [Ω, Matrix.cons_val_zero, Ω₀, Set.mem_ofPred_eq, Set.mem_Icc, src, det,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩,
        fun h ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    by_cases ht : t ∈ Set.Icc (1 / 5 : ℝ) (2 / 5)
    · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]
    · have ht' : ((1 - t) • src (0, 0) + t • det (0, 0)) ∉ Ω 0 := fun h ↦ ht (hmem.mp h)
      rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
  have h00_1 :
      (fun t : ℝ ↦ (Ω 1).indicator (fun _ ↦ (1 : ℝ)) ((1 - t) • src (0, 0) + t • det (0, 0))) =
        (Set.Icc (3 / 5 : ℝ) (4 / 5)).indicator (fun _ ↦ (1 : ℝ)) := by
    funext t
    have hmem :
        ((1 - t) • src (0, 0) + t • det (0, 0)) ∈ Ω 1 ↔ t ∈ Set.Icc (3 / 5 : ℝ) (4 / 5) := by
      simp only [Ω, Matrix.cons_val_one, Matrix.cons_val_zero, Ω₁, Set.mem_ofPred_eq, Set.mem_Icc,
        src, det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩,
        fun h ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    by_cases ht : t ∈ Set.Icc (3 / 5 : ℝ) (4 / 5)
    · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht]
    · have ht' : ((1 - t) • src (0, 0) + t • det (0, 0)) ∉ Ω 1 := fun h ↦ ht (hmem.mp h)
      rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
  have hint : ∀ (ij : Fin 2 × Fin 2) (c : Fin 2), IntervalIntegrable
      (fun t ↦ (Ω c).indicator (fun _ ↦ (1 : ℝ)) ((1 - t) • src ij + t • det ij))
      MeasureTheory.volume 0 1 := by
    intro ij c
    rcases ij with ⟨j, i⟩
    fin_cases j <;> fin_cases i <;> fin_cases c <;> dsimp
    · rw [h00_0]
      exact intervalIntegrable_indicator_Icc_one (1 / 5) (2 / 5)
    · rw [h00_1]
      exact intervalIntegrable_indicator_Icc_one (3 / 5) (4 / 5)
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun t _ ↦ ?_
      have hnot : ((1 - t) • src (0, 1) + t • det (0, 1)) ∉ Ω 0 := by
        simp only [Ω, Matrix.cons_val_zero, Ω₀, Set.mem_ofPred_eq, Set.mem_Icc, src, det,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]
        intro h
        linarith
      simp [hnot]
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun t _ ↦ ?_
      have hnot : ((1 - t) • src (0, 1) + t • det (0, 1)) ∉ Ω 1 := by
        simp only [Ω, Matrix.cons_val_one, Matrix.cons_val_zero, Ω₁, Set.mem_ofPred_eq, Set.mem_Icc,
          src, det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        intro h
        linarith
      simp [hnot]
    · refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun t ht ↦ ?_
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
        (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le zero_le_one).subset) ht
      have hmem : ((1 - t) • src (1, 0) + t • det (1, 0)) ∈ Ω 0 := by
        simp only [Ω, Matrix.cons_val_zero, Ω₀, Set.mem_ofPred_eq, Set.mem_Icc, src, det,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]
        exact ⟨⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩,
          ⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩⟩
      simp [hmem]
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ ?_
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
        (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le zero_le_one).subset) ht
      have hnot : ((1 - t) • src (1, 0) + t • det (1, 0)) ∉ Ω 1 := by
        simp only [Ω, Matrix.cons_val_one, Matrix.cons_val_zero, Ω₁, Set.mem_ofPred_eq, Set.mem_Icc,
          src, det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        intro h
        linarith [htIcc.2, h.1.1]
      simp [hnot]
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ ?_
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
        (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le zero_le_one).subset) ht
      have hnot : ((1 - t) • src (1, 1) + t • det (1, 1)) ∉ Ω 0 := by
        simp only [Ω, Matrix.cons_val_zero, Ω₀, Set.mem_ofPred_eq, Set.mem_Icc, src, det,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one]
        intro h
        linarith [htIcc.1, h.1.2]
      simp [hnot]
    · refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun t ht ↦ ?_
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
        (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le zero_le_one).subset) ht
      have hmem : ((1 - t) • src (1, 1) + t • det (1, 1)) ∈ Ω 1 := by
        simp only [Ω, Matrix.cons_val_one, Matrix.cons_val_zero, Ω₁, Set.mem_ofPred_eq, Set.mem_Icc,
          src, det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact ⟨⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩,
          ⟨by linarith [htIcc.1], by linarith [htIcc.2]⟩⟩
      simp [hmem]
  have hnorm00 : ‖det (0, 0) - src (0, 0)‖ = (5 : ℝ) := by
    rw [EuclideanSpace.norm_eq]
    have hsq : (∑ i : Fin 2, ‖(det (0, 0) - src (0, 0)) i‖ ^ 2) = 25 := by
      simp [Fin.sum_univ_two, src, det]
      norm_num
    rw [hsq, (by norm_num : (25 : ℝ) = 5 ^ 2), Real.sqrt_sq (by norm_num)]
  have hA00_pos : 0 < raySystemMatrix Ω src det (0, 0) 0 := by
    rw [raySystemMatrix_apply, lineSegmentIntegral_def, hnorm00, h00_0,
      integral_indicator_Icc_one_of_subset (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hbridge : ∀ (E : ℝ) (ij : Fin 2 × Fin 2),
      beerLambertIntensity (piecewiseConstAttenuation Ω (fun _ ↦ X))
          (fun _ ↦ Z ij.2) (src ij) (det ij) E =
        discreteForwardModel (raySystemMatrix Ω src det) Z X ij := by
    intro E ij
    have hvec := beerLambertIntensity_piecewiseConst_eq_discreteForwardModel
      Ω (fun _ ↦ X) (fun i _ ↦ Z i) src det E hint
    exact congr_fun hvec ij
  have hpert : ∀ j : Fin 2,
      -Real.log (discreteForwardModel (raySystemMatrix Ω src det) Z X (j, 0) / Zhat 0) =
        (raySystemMatrix Ω src det *ᵥ X) (j, 0) + Real.log (6 / 5) := by
    intro j
    have h := neg_log_div_discreteForwardModel_perturbed (raySystemMatrix Ω src det) Z Zhat X j 0
      (hZpos 0) (hZhatpos 0)
    simpa [Z, Zhat] using h
  have herr_ne : Real.log (6 / 5) ≠ 0 :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 6 / 5)).ne'
  exact ⟨Ω, X, src, det, Z, Zhat, hdisj, hne0, hne1, rfl, rfl, rfl, hXpos, hZpos, hZhatpos, hZne,
    hA00_pos, hbridge, hpert, herr_ne⟩

end Papers.arxiv_2203_01637
