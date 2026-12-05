module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Huhtanen, Olavi Nevanlinna,
   "Gradients of Quotients and Eigenvalue Problems", arXiv:2211.06051,
   https://arxiv.org/abs/2211.06051, DOI: https://doi.org/10.1007/s10543-025-01064-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06051.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Homogeneous and Gradient Nonlinear Eigenvalue Problems

Formalization of the homogeneous and gradient nonlinear eigenvalue theory from Marko Huhtanen
and Olavi Nevanlinna, *"Gradients of Quotients and Eigenvalue Problems"* (`arXiv:2211.06051`,
BIT Numerical Mathematics, 2025):

* Scaling and unit-sphere reduction for homogeneous nonlinear eigenvalue problems, compactness
  of the unit-sphere extended spectrum in `OnePoint ℂ`, sharp equal-degree closedness and
  compactness results, and counterexamples resolving the unequal-degree closedness and
  equal-degree boundedness discrepancies.
* The complex Euler homogeneous function theorem for differentiable real-valued functions with
  homogeneous conjugate co-gradient, and the resulting quotient recovery identity.
* Non-emptiness of the spectrum for equal-degree homogeneous gradient eigenvalue problems with
  non-vanishing denominator on nonzero vectors.
* Reality and quotient containment of the spectrum when inner products are real and the
  denominator does not vanish, together with an indefinite Hermitian counterexample admitting
  a purely imaginary eigenvalue.
* Homogenized linear systems, Hermitian linear systems as gradient eigenvalue problems, the
  non-homogeneous discretized Gross–Pitaevskii problem, and an `ℝ`-linear skew-symmetric
  perturbation with empty spectrum whose trial quotient recovers the Hermitian linear problem.
-/

namespace Papers.arxiv_2211_06051

open Complex Filter Matrix Metric Set
open scoped ComplexConjugate InnerProductSpace Topology

public section

variable {n : ℕ}

private lemma isHomogeneous_iff'
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {k l : ℝ} :
    IsHomogeneous A B k l ↔
      0 ≤ k ∧ 0 ≤ l ∧
        (∀ (r : ℝ), 0 < r → ∀ z : EuclideanSpace ℂ (Fin n),
          A ((r : ℂ) • z) = ((r ^ k : ℝ) : ℂ) • A z ∧
          B ((r : ℂ) • z) = ((r ^ l : ℝ) : ℂ) • B z) := by
  rw [isHomogeneous_iff_polar]
  constructor
  · rintro ⟨hk, hl, h⟩
    refine ⟨hk, hl, fun r hr z ↦ ?_⟩
    simpa using h r 0 z hr
  · rintro ⟨hk, hl, h⟩
    refine ⟨hk, hl, fun r θ z hr ↦ ?_⟩
    rw [mul_smul]
    exact h r hr _

/-! ### Scaling, unit-sphere reduction, and spectral compactness -/

/-- Scaling an eigenvector `z` of a `(k, l)`-homogeneous eigenvalue problem by a positive real
factor `r` scales the eigenvalue by `r ^ (k - l)`. -/
theorem homogeneous_eigenvector_scale
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {k l r : ℝ} {lam : ℂ}
    {z : EuclideanSpace ℂ (Fin n)}
    (hhom : IsHomogeneous A B k l) (heig : IsEigenvector A B lam z) (hr : 0 < r) :
    IsEigenvector A B (((r ^ (k - l) : ℝ) : ℂ) * lam) ((r : ℂ) • z) := by
  rcases isHomogeneous_iff'.mp hhom with ⟨_, _, hscale⟩
  rcases isEigenvector_iff.mp heig with ⟨hz, hAB⟩
  rw [isEigenvector_iff]
  refine ⟨smul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz, ?_⟩
  rcases hscale r hr z with ⟨hA, hB⟩
  rw [hA, hB, hAB, smul_smul, smul_smul]
  congr 1
  have hrpow : (r ^ (k - l) : ℝ) * r ^ l = r ^ k := by
    rw [← Real.rpow_add hr, sub_add_cancel]
  calc
    ((r ^ k : ℝ) : ℂ) * lam
        = (((r ^ (k - l) : ℝ) * r ^ l : ℝ) : ℂ) * lam := by rw [hrpow]
    _ = ((r ^ (k - l) : ℝ) : ℂ) * lam * ((r ^ l : ℝ) : ℂ) := by
        push_cast
        ring

/-- Every finite eigenvalue of a `(k, l)`-homogeneous problem arises by positive real scaling
`r ^ (k - l)` from a unit-sphere eigenvalue. -/
theorem homogeneous_unit_sphere_reduction
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {k l : ℝ}
    (hhom : IsHomogeneous A B k l) (lam : ℂ) :
    lam ∈ finiteSpectrum A B ↔
      ∃ (r : ℝ) (μ : ℂ), 0 < r ∧ μ ∈ unitSphereSpectrum A B ∧
        lam = ((r ^ (k - l) : ℝ) : ℂ) * μ := by
  constructor
  · intro hmem
    rcases mem_finiteSpectrum_iff.mp hmem with ⟨z, hz, hAB⟩
    set r : ℝ := ‖z‖
    have hr : 0 < r := norm_pos_iff.mpr hz
    have hinv : 0 < r⁻¹ := inv_pos.mpr hr
    have hsc := isEigenvector_iff.mp
      (homogeneous_eigenvector_scale hhom (isEigenvector_iff.mpr ⟨hz, hAB⟩) hinv)
    set u : EuclideanSpace ℂ (Fin n) := ((r⁻¹ : ℝ) : ℂ) • z
    set μ : ℂ := (((r⁻¹) ^ (k - l) : ℝ) : ℂ) * lam
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hinv.le]
      exact inv_mul_cancel₀ hr.ne'
    refine ⟨r, μ, hr, mem_unitSphereSpectrum_iff.mpr ⟨u, hu, hsc.2⟩, ?_⟩
    have hrpow : (r ^ (k - l) : ℝ) * (r⁻¹) ^ (k - l) = 1 := by
      rw [← Real.mul_rpow hr.le hinv.le, mul_inv_cancel₀ hr.ne', Real.one_rpow]
    calc
      lam = (1 : ℂ) * lam := (one_mul lam).symm
      _ = (((r ^ (k - l) : ℝ) * (r⁻¹) ^ (k - l) : ℝ) : ℂ) * lam := by rw [hrpow]; norm_num
      _ = ((r ^ (k - l) : ℝ) : ℂ) * μ := by
          simp only [μ, Complex.ofReal_mul, mul_assoc]
  · rintro ⟨r, μ, hr, hμ, rfl⟩
    rcases mem_unitSphereSpectrum_iff.mp hμ with ⟨u, hu, hAB⟩
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu
      norm_num at hu
    have hsc := isEigenvector_iff.mp
      (homogeneous_eigenvector_scale hhom (isEigenvector_iff.mpr ⟨hu0, hAB⟩) hr)
    exact mem_finiteSpectrum_iff.mpr ⟨(r : ℂ) • u, hsc.1, hsc.2⟩

/-- When the homogeneity degrees coincide, the finite spectrum equals the unit-sphere
spectrum. -/
theorem finiteSpectrum_eq_unitSphereSpectrum_of_eq_deg
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {k : ℝ}
    (hhom : IsHomogeneous A B k k) :
    finiteSpectrum A B = unitSphereSpectrum A B := by
  ext lam
  rw [homogeneous_unit_sphere_reduction hhom]
  constructor
  · rintro ⟨r, μ, _, hμ, rfl⟩
    simpa [sub_self, Real.rpow_zero] using hμ
  · intro hlam
    refine ⟨1, lam, zero_lt_one, hlam, ?_⟩
    simp [sub_self]

/-- For continuous operators `A` and `B`, the unit-sphere finite spectrum is closed in `ℂ`. -/
theorem isClosed_unitSphereSpectrum
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hA : Continuous A) (hB : Continuous B) :
    IsClosed (unitSphereSpectrum A B) := by
  refine IsSeqClosed.isClosed fun u lam hu hlim ↦ ?_
  have hex : ∀ j, ∃ z : EuclideanSpace ℂ (Fin n), z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ∧
      A z = u j • B z := fun j ↦ by
    rcases mem_unitSphereSpectrum_iff.mp (hu j) with ⟨z, hz, hAB⟩
    exact ⟨z, by simpa [mem_sphere_zero_iff_norm] using hz, hAB⟩
  choose z hz hAB using hex
  have hcomp : IsCompact (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := isCompact_sphere 0 1
  rcases hcomp.tendsto_subseq hz with ⟨z₀, hz₀, φ, hφ, hzlim⟩
  have hAlim : Tendsto (fun j ↦ A (z (φ j))) atTop (𝓝 (A z₀)) :=
    (hA.tendsto z₀).comp hzlim
  have hBlim : Tendsto (fun j ↦ u (φ j) • B (z (φ j))) atTop (𝓝 (lam • B z₀)) :=
    (hlim.comp hφ.tendsto_atTop).smul ((hB.tendsto z₀).comp hzlim)
  have heq : (fun j ↦ A (z (φ j))) = fun j ↦ u (φ j) • B (z (φ j)) :=
    funext fun j ↦ hAB (φ j)
  rw [heq] at hAlim
  refine mem_unitSphereSpectrum_iff.mpr ⟨z₀, ?_, tendsto_nhds_unique hAlim hBlim⟩
  simpa [mem_sphere_zero_iff_norm] using hz₀

private lemma isCompact_unitSphereSpectrum_of_B_ne_zero
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hA : Continuous A) (hB : Continuous B)
    (hBne : ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 → B z ≠ 0) :
    IsCompact (unitSphereSpectrum A B) := by
  have hclosed : IsClosed (unitSphereSpectrum A B) := isClosed_unitSphereSpectrum hA hB
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  by_cases hne : (sphere (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty
  · have hcomp : IsCompact (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := isCompact_sphere 0 1
    rcases hcomp.exists_isMaxOn hne hA.norm.continuousOn with ⟨zA, _, hzA⟩
    rcases hcomp.exists_isMinOn hne hB.norm.continuousOn with ⟨zB, hzBmem, hzB⟩
    have hBpos : 0 < ‖B zB‖ :=
      norm_pos_iff.mpr (hBne zB (by simpa [mem_sphere_zero_iff_norm] using hzBmem))
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨‖A zA‖ / ‖B zB‖, ?_⟩
    intro lam hlam
    rcases mem_unitSphereSpectrum_iff.mp hlam with ⟨z, hz, hAB⟩
    have hzmem : z ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      simpa [mem_sphere_zero_iff_norm] using hz
    have hnormA : ‖A z‖ ≤ ‖A zA‖ := hzA hzmem
    have hnormB : ‖B zB‖ ≤ ‖B z‖ := hzB hzmem
    have hmul : ‖lam‖ * ‖B zB‖ ≤ ‖A zA‖ := by
      calc
        ‖lam‖ * ‖B zB‖ ≤ ‖lam‖ * ‖B z‖ :=
          mul_le_mul_of_nonneg_left hnormB (norm_nonneg lam)
        _ = ‖lam • B z‖ := (norm_smul lam (B z)).symm
        _ = ‖A z‖ := by rw [← hAB]
        _ ≤ ‖A zA‖ := hnormA
    rw [mem_closedBall_zero_iff]
    exact (le_div_iff₀ hBpos).mpr hmul
  · have hempty : unitSphereSpectrum A B = ∅ := by
      ext lam
      simp only [mem_unitSphereSpectrum_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro z hz
      exfalso
      exact hne ⟨z, by simpa [mem_sphere_zero_iff_norm] using hz⟩
    rw [hempty]
    exact Bornology.isBounded_empty

/-- For an equal-degree homogeneous continuous problem with `B z ≠ 0` on all nonzero vectors,
the finite spectrum is compact in `ℂ`. -/
theorem isCompact_finiteSpectrum_of_eq_deg_of_B_ne_zero
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {k : ℝ}
    (hhom : IsHomogeneous A B k k) (hA : Continuous A) (hB : Continuous B)
    (hBne : ∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 → B z ≠ 0) :
    IsCompact (finiteSpectrum A B) := by
  rw [finiteSpectrum_eq_unitSphereSpectrum_of_eq_deg hhom]
  refine isCompact_unitSphereSpectrum_of_B_ne_zero hA hB fun z hz ↦ hBne z ?_
  intro h0
  rw [h0, norm_zero] at hz
  norm_num at hz

/-- Counterexample showing that for equal homogeneity degrees `k = l`, the finite spectrum in `ℂ`
need not be bounded when `∞` is an eigenvalue (i.e., when `B` vanishes on some nonzero vector). -/
theorem erratum_thm3_1_unbounded_eq_deg :
    let A : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      fun z ↦ ((‖z‖ ^ 2 : ℝ) : ℂ) • z
    let B : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
      fun z ↦ ((‖z 0‖ ^ 2 : ℝ) : ℂ) • z
    Continuous A ∧ Continuous B ∧ IsHomogeneous A B 3 3 ∧
      (∀ z : EuclideanSpace ℂ (Fin 2), z ≠ 0 → A z ≠ 0 ∨ B z ≠ 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ 1 → (((1 / t ^ 2 : ℝ) : ℂ)) ∈ finiteSpectrum A B) ∧
      ¬ Bornology.IsBounded (finiteSpectrum A B) := by
  intro A B
  have hAcont : Continuous A :=
    (Complex.continuous_ofReal.comp (continuous_norm.pow 2)).smul continuous_id
  have hBcont : Continuous B :=
    (Complex.continuous_ofReal.comp (((PiLp.continuous_apply 2 _ 0).norm).pow 2)).smul
      continuous_id
  have hhom : IsHomogeneous A B 3 3 := by
    rw [isHomogeneous_iff']
    refine ⟨by norm_num, by norm_num, fun r hr z ↦ ?_⟩
    have hcube : (r ^ (3 : ℝ) : ℝ) = r ^ 2 * r := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    constructor
    · simp only [A, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_pow, smul_smul]
      congr 1
      rw [hcube]
      push_cast
      ring
    · simp only [B, PiLp.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, mul_pow, smul_smul]
      congr 1
      rw [hcube]
      push_cast
      ring
  have hnondeg : ∀ z : EuclideanSpace ℂ (Fin 2), z ≠ 0 → A z ≠ 0 ∨ B z ≠ 0 := by
    intro z hz
    left
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))) hz
  have hmem : ∀ t : ℝ, 0 < t → t ≤ 1 → (((1 / t ^ 2 : ℝ) : ℂ)) ∈ finiteSpectrum A B := by
    intro t ht ht1
    set z : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![(t : ℂ), (Real.sqrt (1 - t ^ 2) : ℂ)]
    have hnonneg : 0 ≤ 1 - t ^ 2 := by nlinarith
    have hnormsq : ‖z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [z, Complex.norm_real, Real.norm_of_nonneg ht.le,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnonneg]
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnormsq
      norm_num at hnormsq
    have hz_coord : ‖z 0‖ ^ 2 = t ^ 2 := by
      simp [z, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [mem_finiteSpectrum_iff]
    refine ⟨z, hz0, ?_⟩
    simp only [A, B, hnormsq, hz_coord, smul_smul]
    congr 1
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast
    field_simp [ht_ne]
  have hunbdd : ¬ Bornology.IsBounded (finiteSpectrum A B) := by
    intro hb
    rcases (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hb with ⟨R, hR⟩
    set t : ℝ := (max R 0 + 2)⁻¹
    have ht : 0 < t := inv_pos.mpr (by positivity)
    have ht1 : t ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      linarith [le_max_right R 0]
    have hball := hR (hmem t ht ht1)
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hball
    have hlt : R < 1 / t ^ 2 := by
      have hge : max R 0 + 2 ≥ 2 := by linarith [le_max_right R 0]
      have h1 : 1 / t ^ 2 = (max R 0 + 2) ^ 2 := by
        simp [t]
      rw [h1]
      nlinarith [le_max_left R 0]
    linarith
  exact ⟨hAcont, hBcont, hhom, hnondeg, hmem, hunbdd⟩

/-- For continuous operators `A` and `B` with no common nonzero zero, the unit-sphere extended
spectrum is compact in the Riemann sphere `OnePoint ℂ`. -/
theorem isCompact_unitSphereExtendedSpectrum
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    (hA : Continuous A) (hB : Continuous B)
    (hnondeg : ∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 → A z ≠ 0 ∨ B z ≠ 0) :
    IsCompact (unitSphereExtendedSpectrum A B) := by
  refine IsClosed.isCompact ?_
  by_cases hinf : (OnePoint.infty : OnePoint ℂ) ∈ unitSphereExtendedSpectrum A B
  · rw [OnePoint.isClosed_iff_of_mem hinf, coe_preimage_unitSphereExtendedSpectrum]
    exact isClosed_unitSphereSpectrum hA hB
  · rw [OnePoint.isClosed_iff_of_notMem hinf, coe_preimage_unitSphereExtendedSpectrum]
    have hBne : ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 → B z ≠ 0 := by
      intro z hz hBz
      have hz0 : z ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hz
        norm_num at hz
      have hAz : A z ≠ 0 := (hnondeg z hz0).resolve_right (not_not.mpr hBz)
      exact hinf (mem_unitSphereExtendedSpectrum_infty_iff.mpr ⟨z, hz, hBz, hAz⟩)
    exact ⟨isClosed_unitSphereSpectrum hA hB,
      isCompact_unitSphereSpectrum_of_B_ne_zero hA hB hBne⟩

/-- For an equal-degree homogeneous continuous problem with no common nonzero zero, the extended
spectrum equals the unit-sphere extended spectrum and is compact in `OnePoint ℂ`. -/
theorem isCompact_extendedSpectrum_of_eq_deg
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {k : ℝ}
    (hhom : IsHomogeneous A B k k) (hA : Continuous A) (hB : Continuous B)
    (hnondeg : ∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 → A z ≠ 0 ∨ B z ≠ 0) :
    extendedSpectrum A B = unitSphereExtendedSpectrum A B ∧
      IsCompact (extendedSpectrum A B) := by
  have heq : extendedSpectrum A B = unitSphereExtendedSpectrum A B := by
    ext x
    cases x with
    | infty =>
      simp only [mem_extendedSpectrum_infty_iff, mem_unitSphereExtendedSpectrum_infty_iff]
      constructor
      · rintro ⟨z, hz, hBz, hAz⟩
        rcases isHomogeneous_iff.mp hhom with ⟨_, _, hscale⟩
        set r : ℝ := ‖z‖
        have hr : 0 < r := norm_pos_iff.mpr hz
        have hinv : 0 < r⁻¹ := inv_pos.mpr hr
        set u : EuclideanSpace ℂ (Fin n) := ((r⁻¹ : ℝ) : ℂ) • z
        have hu : ‖u‖ = 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hinv.le]
          exact inv_mul_cancel₀ hr.ne'
        rcases hscale r⁻¹ hinv z with ⟨hAu, hBu⟩
        refine ⟨u, hu, ?_, ?_⟩
        · rw [show B u = ((r⁻¹ ^ k : ℝ) : ℂ) • B z from hBu, hBz, smul_zero]
        · rw [show A u = ((r⁻¹ ^ k : ℝ) : ℂ) • A z from hAu]
          exact smul_ne_zero
            (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hinv k).ne') hAz
      · rintro ⟨z, hz, hBz, hAz⟩
        refine ⟨z, ?_, hBz, hAz⟩
        intro h0
        rw [h0, norm_zero] at hz
        norm_num at hz
    | coe lam =>
      simp only [mem_extendedSpectrum_some_iff, mem_unitSphereExtendedSpectrum_some_iff,
        finiteSpectrum_eq_unitSphereSpectrum_of_eq_deg hhom]
  exact ⟨heq, heq ▸ isCompact_unitSphereExtendedSpectrum hA hB hnondeg⟩

/-- Counterexample showing that for unequal homogeneity degrees `k ≠ l`, the finite spectrum in
`ℂ` need not be closed even when `A` and `B` are continuous with no common nonzero zero. -/
theorem erratum_thm3_1_not_closed_ne_deg :
    let A : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 1) :=
      fun z ↦ ((‖z‖ : ℝ) : ℂ) • z
    let B : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 1) := fun z ↦ z
    Continuous A ∧ Continuous B ∧ IsHomogeneous A B 2 1 ∧
      (∀ z : EuclideanSpace ℂ (Fin 1), z ≠ 0 → A z ≠ 0 ∨ B z ≠ 0) ∧
      finiteSpectrum A B = {lam : ℂ | ∃ r : ℝ, 0 < r ∧ lam = (r : ℂ)} ∧
      (0 : ℂ) ∈ closure (finiteSpectrum A B) ∧
      (0 : ℂ) ∉ finiteSpectrum A B ∧
      ¬ IsClosed (finiteSpectrum A B) := by
  intro A B
  have hAcont : Continuous A := (Complex.continuous_ofReal.comp continuous_norm).smul continuous_id
  have hBcont : Continuous B := continuous_id
  have hhom : IsHomogeneous A B 2 1 := by
    rw [isHomogeneous_iff]
    refine ⟨by norm_num, by norm_num, fun r hr z ↦ ?_⟩
    have hsq : (r ^ (2 : ℝ) : ℝ) = r * r := by
      rw [Real.rpow_two, sq]
    constructor
    · simp only [A, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le, smul_smul]
      congr 1
      rw [hsq]
      push_cast
      ring
    · simp [B, Real.rpow_one]
  have hnondeg : ∀ z : EuclideanSpace ℂ (Fin 1), z ≠ 0 → A z ≠ 0 ∨ B z ≠ 0 := fun _ hz ↦ Or.inr hz
  have hspec : finiteSpectrum A B = {lam : ℂ | ∃ r : ℝ, 0 < r ∧ lam = (r : ℂ)} := by
    ext lam
    simp only [mem_finiteSpectrum_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hAB⟩
      have hsub : (((‖z‖ : ℝ) : ℂ) - lam) • z = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact hAB
      have hlam : ((‖z‖ : ℝ) : ℂ) - lam = 0 := (smul_eq_zero.mp hsub).resolve_right hz
      exact ⟨‖z‖, norm_pos_iff.mpr hz, (sub_eq_zero.mp hlam).symm⟩
    · rintro ⟨r, hr, rfl⟩
      set z : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 (r : ℂ)
      have hzn : ‖z‖ = r := by
        simp [z, Complex.norm_real, Real.norm_of_nonneg hr.le]
      have hz0 : z ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hzn
        linarith
      exact ⟨z, hz0, by simp [A, B, hzn]⟩
  have h0not : (0 : ℂ) ∉ finiteSpectrum A B := by
    rw [hspec]
    rintro ⟨r, hr, h0⟩
    have hr0 : r = 0 := Complex.ofReal_eq_zero.mp h0.symm
    linarith
  have h0cl : (0 : ℂ) ∈ closure (finiteSpectrum A B) := by
    let u : ℕ → ℂ := fun m ↦ ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have humem : ∀ m : ℕ, u m ∈ finiteSpectrum A B := by
      intro m
      rw [hspec]
      exact ⟨((m : ℝ) + 1)⁻¹, by positivity, rfl⟩
    have hulim : Tendsto u atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun m ↦ by simp [one_div])
      have hcomp : Tendsto (fun m : ℕ ↦ ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ))
          atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp hreal
      simpa only [u, Complex.ofReal_zero] using hcomp
    exact mem_closure_of_tendsto hulim (Filter.Eventually.of_forall humem)
  have hnotcl : ¬ IsClosed (finiteSpectrum A B) := by
    intro hcl
    rw [← hcl.closure_eq] at h0not
    exact h0not h0cl
  exact ⟨hAcont, hBcont, hhom, hnondeg, hspec, h0cl, h0not, hnotcl⟩

/-- Homogenizing a `(k, l)`-homogeneous eigenvalue problem with `l ≤ k` by replacing `B z` with
`‖z‖ ^ (k - l) • B z` yields an equal-degree `(k, k)`-homogeneous problem with the same
unit-sphere eigenvectors and spectrum, and whose finite spectrum equals the original unit-sphere
spectrum. -/
theorem homogenize_eq_deg
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)} {k l : ℝ}
    (hhom : IsHomogeneous A B k l) (hlk : l ≤ k) :
    let B' : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
      fun z ↦ ((‖z‖ ^ (k - l) : ℝ) : ℂ) • B z
    IsHomogeneous A B' k k ∧
      (Continuous B → Continuous B') ∧
      (∀ (lam : ℂ) (z : EuclideanSpace ℂ (Fin n)), ‖z‖ = 1 →
        (IsEigenvector A B' lam z ↔ IsEigenvector A B lam z)) ∧
      unitSphereSpectrum A B' = unitSphereSpectrum A B ∧
      finiteSpectrum A B' = unitSphereSpectrum A B := by
  intro B'
  rcases isHomogeneous_iff.mp hhom with ⟨hk, hl, hscale⟩
  have hhom' : IsHomogeneous A B' k k := by
    rw [isHomogeneous_iff]
    refine ⟨hk, hk, fun r hr z ↦ ?_⟩
    rcases hscale r hr z with ⟨hA, hB⟩
    refine ⟨hA, ?_⟩
    simp only [B', norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Real.mul_rpow hr.le (norm_nonneg z), hB, smul_smul]
    congr 1
    have hrpow : (r ^ (k - l) : ℝ) * r ^ l = r ^ k := by
      rw [← Real.rpow_add hr, sub_add_cancel]
    calc
      (((r ^ (k - l) * ‖z‖ ^ (k - l) : ℝ) : ℂ) * ((r ^ l : ℝ) : ℂ))
          = (((r ^ (k - l) * r ^ l) * ‖z‖ ^ (k - l) : ℝ) : ℂ) := by push_cast; ring
      _ = ((r ^ k * ‖z‖ ^ (k - l) : ℝ) : ℂ) := by rw [hrpow]
      _ = ((r ^ k : ℝ) : ℂ) * ((‖z‖ ^ (k - l) : ℝ) : ℂ) := by push_cast; ring
  have hcont' : Continuous B → Continuous B' := fun hB ↦
    (Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const (sub_nonneg.mpr hlk)).comp continuous_norm)).smul hB
  have hB'_unit : ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 → B' z = B z := by
    intro z hz
    simp [B', hz]
  have heig : ∀ (lam : ℂ) (z : EuclideanSpace ℂ (Fin n)), ‖z‖ = 1 →
      (IsEigenvector A B' lam z ↔ IsEigenvector A B lam z) := by
    intro lam z hz
    simp [isEigenvector_iff, hB'_unit z hz]
  have hus : unitSphereSpectrum A B' = unitSphereSpectrum A B := by
    ext lam
    simp only [mem_unitSphereSpectrum_iff]
    constructor
    · rintro ⟨z, hz, hAB⟩
      exact ⟨z, hz, by simpa [hB'_unit z hz] using hAB⟩
    · rintro ⟨z, hz, hAB⟩
      exact ⟨z, hz, by simpa [hB'_unit z hz] using hAB⟩
  have hfin : finiteSpectrum A B' = unitSphereSpectrum A B := by
    rw [finiteSpectrum_eq_unitSphereSpectrum_of_eq_deg hhom', hus]
  exact ⟨hhom', hcont', heig, hus, hfin⟩

/-! ### Complex Euler homogeneous function theorem -/

/-- Complex Euler homogeneous function theorem: if `f : ℂⁿ → ℝ` is differentiable with `f 0 = 0`
and its conjugate co-gradient is `k`-homogeneous (`k ≥ 0`), then
`(k + 1) * f z = 2 Re (∂f/∂z̄ (z), z)` and `f` is `(k + 1)`-homogeneous. -/
theorem euler_identity_of_homogeneous_conjCoGrad
    {f : EuclideanSpace ℂ (Fin n) → ℝ} {k : ℝ}
    (hf : Differentiable ℝ f) (hf0 : f 0 = 0) (hk : 0 ≤ k)
    (hhom : ∀ (r : ℝ), 0 < r → ∀ z : EuclideanSpace ℂ (Fin n),
      conjCoGrad f ((r : ℂ) • z) = ((r ^ k : ℝ) : ℂ) • conjCoGrad f z) :
    (∀ z : EuclideanSpace ℂ (Fin n), (k + 1) * f z = 2 * (cInner (conjCoGrad f z) z).re) ∧
    (∀ (r : ℝ), 0 < r → ∀ z : EuclideanSpace ℂ (Fin n), f ((r : ℂ) • z) = r ^ (k + 1) * f z) := by
  have hk1_pos : 0 < k + 1 := by linarith
  have hk1_ne : k + 1 ≠ 0 := hk1_pos.ne'
  have hmain : ∀ (R : ℝ), 0 < R → ∀ z : EuclideanSpace ℂ (Fin n),
      f ((R : ℂ) • z) = (2 / (k + 1)) * R ^ (k + 1) * (cInner (conjCoGrad f z) z).re := by
    intro R hR z
    set c : ℝ := (cInner (conjCoGrad f z) z).re
    let φ : ℝ → ℝ := fun r ↦ f ((r : ℂ) • z) - (2 / (k + 1)) * r ^ (k + 1) * c
    have hcont : ContinuousOn φ (Icc 0 R) := by
      have h1 : Continuous (fun r : ℝ ↦ f ((r : ℂ) • z)) :=
        hf.continuous.comp ((Complex.continuous_ofReal.smul continuous_const))
      have h2 : ContinuousOn (fun r : ℝ ↦ r ^ (k + 1)) (Icc 0 R) :=
        Continuous.continuousOn (Real.continuous_rpow_const hk1_pos.le)
      exact h1.continuousOn.sub ((continuousOn_const.mul h2).mul continuousOn_const)
    have hderiv : ∀ r ∈ Ioo 0 R, HasDerivAt φ 0 r := by
      intro r hr
      have hrpos : 0 < r := hr.1
      have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) • z) z r := by
        have h : (fun t : ℝ ↦ (t : ℂ) • z) = fun t : ℝ ↦ t • z :=
          funext fun t ↦ Complex.coe_smul t z
        rw [h]
        simpa using (hasDerivAt_id r).smul_const z
      have hcomp : HasDerivAt (fun t : ℝ ↦ f ((t : ℂ) • z))
          (fderiv ℝ f ((r : ℂ) • z) z) r :=
        (hf ((r : ℂ) • z)).hasFDerivAt.comp_hasDerivAt r hline
      have hcomp_val : fderiv ℝ f ((r : ℂ) • z) z = 2 * r ^ k * c := by
        rw [fderiv_eq_two_mul_re_cInner_conjCoGrad (hf ((r : ℂ) • z)) z,
          hhom r hrpos z, cInner_smul_left, Complex.re_ofReal_mul]
        ring
      rw [hcomp_val] at hcomp
      have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) ((k + 1) * r ^ k) r := by
        have h := Real.hasDerivAt_rpow_const (x := r) (p := k + 1) (Or.inl hrpos.ne')
        simpa [add_sub_cancel_right] using h
      have hterm : HasDerivAt (fun t : ℝ ↦ (2 / (k + 1)) * t ^ (k + 1) * c)
          ((2 / (k + 1)) * ((k + 1) * r ^ k) * c) r :=
        (hrpow.const_mul (2 / (k + 1))).mul_const c
      have hzero : 2 * r ^ k * c - (2 / (k + 1)) * ((k + 1) * r ^ k) * c = 0 := by
        field_simp [hk1_ne]
        ring
      have hsub := hcomp.fun_sub hterm
      rw [hzero] at hsub
      exact hsub
    rcases exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hR hcont hderiv with ⟨_, _, hslope⟩
    have hdiff : φ R - φ 0 = 0 := by
      have hdiv : (φ R - φ 0) / (R - 0) = 0 := hslope.symm
      rw [sub_zero, div_eq_zero_iff] at hdiv
      exact hdiv.resolve_right hR.ne'
    have hφ0 : φ 0 = 0 := by
      simp [φ, hf0, Real.zero_rpow hk1_ne]
    rw [hφ0, sub_zero] at hdiff
    exact sub_eq_zero.mp hdiff
  have heuler : ∀ z : EuclideanSpace ℂ (Fin n),
      (k + 1) * f z = 2 * (cInner (conjCoGrad f z) z).re := by
    intro z
    have h1 := hmain 1 zero_lt_one z
    simp only [Complex.ofReal_one, one_smul, Real.one_rpow, mul_one] at h1
    rw [h1]
    field_simp [hk1_ne]
  refine ⟨heuler, fun r hr z ↦ ?_⟩
  rw [hmain r hr z]
  have hz := heuler z
  have hre : (2 / (k + 1)) * (cInner (conjCoGrad f z) z).re = f z := by
    field_simp [hk1_ne]
    linarith
  calc
    (2 / (k + 1)) * r ^ (k + 1) * (cInner (conjCoGrad f z) z).re
        = r ^ (k + 1) * ((2 / (k + 1)) * (cInner (conjCoGrad f z) z).re) := by ring
    _ = r ^ (k + 1) * f z := by rw [hre]

/-- An equal-degree homogeneous gradient eigenvalue problem on `ℂⁿ` (`n > 0`) whose denominator
`g` does not vanish on nonzero vectors has non-empty finite spectrum. -/
theorem cor3_2_gradient_nonempty_spectrum
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} {k : ℝ}
    (hn : 0 < n)
    (hgrad : IsGradientEigenvalueProblem A B f g)
    (hhom : IsHomogeneous A B k k)
    (hgne : ∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 → g z ≠ 0) :
    (finiteSpectrum A B).Nonempty := by
  rcases isGradientEigenvalueProblem_iff.mp hgrad with ⟨hf, hg, hf0, hg0, hA, hB⟩
  rcases isHomogeneous_iff.mp hhom with ⟨hk, _, hscale⟩
  have hhomf : ∀ (r : ℝ), 0 < r → ∀ z : EuclideanSpace ℂ (Fin n),
      conjCoGrad f ((r : ℂ) • z) = ((r ^ k : ℝ) : ℂ) • conjCoGrad f z := by
    intro r hr z
    rw [← hA, ← hA]
    exact (hscale r hr z).1
  have hhomg : ∀ (r : ℝ), 0 < r → ∀ z : EuclideanSpace ℂ (Fin n),
      conjCoGrad g ((r : ℂ) • z) = ((r ^ k : ℝ) : ℂ) • conjCoGrad g z := by
    intro r hr z
    rw [← hB, ← hB]
    exact (hscale r hr z).2
  have hf_scale := (euler_identity_of_homogeneous_conjCoGrad hf hf0 hk hhomf).2
  have hg_scale := (euler_identity_of_homogeneous_conjCoGrad hg hg0 hk hhomg).2
  let q : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ f z / g z
  have hq_scale : ∀ (r : ℝ), 0 < r → ∀ z : EuclideanSpace ℂ (Fin n),
      q ((r : ℂ) • z) = q z := by
    intro r hr z
    simp only [q, hf_scale r hr z, hg_scale r hr z]
    exact mul_div_mul_left (f z) (g z) (Real.rpow_pos_of_pos hr (k + 1)).ne'
  have hne : (sphere (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ), ?_⟩
    simp
  have hqcont : ContinuousOn q (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := by
    refine hf.continuous.continuousOn.div hg.continuous.continuousOn fun z hz ↦ hgne z ?_
    intro h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hz
    norm_num at hz
  rcases (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).exists_isMaxOn hne hqcont with
    ⟨z₀, hz₀mem, hz₀max⟩
  have hz₀_norm : ‖z₀‖ = 1 := by
    simpa [mem_sphere_zero_iff_norm] using hz₀mem
  have hz₀0 : z₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz₀_norm
    norm_num at hz₀_norm
  have hq_le : ∀ y : EuclideanSpace ℂ (Fin n), y ≠ 0 → q y ≤ q z₀ := by
    intro y hy
    have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hinv : 0 < ‖y‖⁻¹ := inv_pos.mpr hr
    set u : EuclideanSpace ℂ (Fin n) := ((‖y‖⁻¹ : ℝ) : ℂ) • y
    have hu : u ∈ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hinv.le, inv_mul_cancel₀ hr.ne']
    have hqu : q u = q y := hq_scale ‖y‖⁻¹ hinv y
    rw [← hqu]
    exact hz₀max hu
  have hloc : IsLocalMax q z₀ := by
    refine Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds ?_) fun y hy ↦ hq_le y hy
    simpa using hz₀0
  have hfderiv0 : fderiv ℝ q z₀ = 0 := hloc.fderiv_eq_zero
  have hqdiff : DifferentiableAt ℝ q z₀ := by
    have hqeq : q = fun y ↦ f y * (g y)⁻¹ := by
      ext y
      exact div_eq_mul_inv (f y) (g y)
    rw [hqeq]
    exact (hf z₀).fun_mul ((hg z₀).inv (hgne z₀ hz₀0))
  have hgrad0 : conjCoGrad q z₀ = 0 :=
    (conjCoGrad_eq_zero_iff_fderiv_eq_zero hqdiff).mpr hfderiv0
  have hdiv := conjCoGrad_div (hf z₀) (hg z₀) (hgne z₀ hz₀0)
  rw [show conjCoGrad (fun y ↦ f y / g y) z₀ = conjCoGrad q z₀ from rfl, hgrad0] at hdiv
  have hginv : ((g z₀ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (hgne z₀ hz₀0))
  have hsub0 : conjCoGrad f z₀ - ((f z₀ / g z₀ : ℝ) : ℂ) • conjCoGrad g z₀ = 0 :=
    (smul_eq_zero.mp hdiv.symm).resolve_left hginv
  have hAB : A z₀ = ((f z₀ / g z₀ : ℝ) : ℂ) • B z₀ := by
    rw [hA z₀, hB z₀]
    exact sub_eq_zero.mp hsub0
  exact ⟨((f z₀ / g z₀ : ℝ) : ℂ), mem_finiteSpectrum_iff.mpr ⟨z₀, hz₀0, hAB⟩⟩

/-- Quotient recovery for a homogeneous gradient eigenvalue problem: Euler's identity expresses
`(k + 1) f(z)` and `(l + 1) g(z)` as `2 Re (A(z), z)` and `2 Re (B(z), z)`, so
`Re (A(z), z) / Re (B(z), z) = ((k + 1) f(z)) / ((l + 1) g(z))`. -/
theorem thm3_3_quotient_recovery
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} {k l : ℝ}
    (hgrad : IsGradientEigenvalueProblem A B f g)
    (hhom : IsHomogeneous A B k l)
    (z : EuclideanSpace ℂ (Fin n)) :
    (k + 1) * f z = 2 * (cInner (A z) z).re ∧
      (l + 1) * g z = 2 * (cInner (B z) z).re ∧
      (cInner (A z) z).re / (cInner (B z) z).re = ((k + 1) * f z) / ((l + 1) * g z) := by
  rcases isGradientEigenvalueProblem_iff.mp hgrad with ⟨hf, hg, hf0, hg0, hA, hB⟩
  rcases isHomogeneous_iff.mp hhom with ⟨hk, hl, hscale⟩
  have hhomf : ∀ (r : ℝ), 0 < r → ∀ y : EuclideanSpace ℂ (Fin n),
      conjCoGrad f ((r : ℂ) • y) = ((r ^ k : ℝ) : ℂ) • conjCoGrad f y := by
    intro r hr y
    rw [← hA, ← hA]
    exact (hscale r hr y).1
  have hhomg : ∀ (r : ℝ), 0 < r → ∀ y : EuclideanSpace ℂ (Fin n),
      conjCoGrad g ((r : ℂ) • y) = ((r ^ l : ℝ) : ℂ) • conjCoGrad g y := by
    intro r hr y
    rw [← hB, ← hB]
    exact (hscale r hr y).2
  have hef : (k + 1) * f z = 2 * (cInner (A z) z).re := by
    rw [hA z]
    exact (euler_identity_of_homogeneous_conjCoGrad hf hf0 hk hhomf).1 z
  have heg : (l + 1) * g z = 2 * (cInner (B z) z).re := by
    rw [hB z]
    exact (euler_identity_of_homogeneous_conjCoGrad hg hg0 hl hhomg).1 z
  refine ⟨hef, heg, ?_⟩
  rw [hef, heg, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- For a homogeneous gradient eigenvalue problem with `g z ≠ 0` on nonzero vectors and real
inner products `(A z, z), (B z, z) ∈ ℝ`, every finite eigenvalue is real and equals
`(A z, z) / (B z, z)` for a nonzero vector `z` with `(B z, z) ≠ 0`. -/
theorem cor3_4_real_spectrum_and_containment
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {f g : EuclideanSpace ℂ (Fin n) → ℝ} {k l : ℝ}
    (hgrad : IsGradientEigenvalueProblem A B f g)
    (hhom : IsHomogeneous A B k l)
    (hgne : ∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 → g z ≠ 0)
    (hreal : ∀ z : EuclideanSpace ℂ (Fin n),
      (cInner (A z) z).im = 0 ∧ (cInner (B z) z).im = 0)
    {lam : ℂ} (hlam : lam ∈ finiteSpectrum A B) :
    lam.im = 0 ∧
      lam ∈ {μ : ℂ | ∃ z : EuclideanSpace ℂ (Fin n),
        z ≠ 0 ∧ cInner (B z) z ≠ 0 ∧ μ = cInner (A z) z / cInner (B z) z} := by
  rcases mem_finiteSpectrum_iff.mp hlam with ⟨z, hz, hAB⟩
  rcases isHomogeneous_iff.mp hhom with ⟨_, hl, _⟩
  have heuler := (thm3_3_quotient_recovery hgrad hhom z).2.1
  have hl1 : l + 1 ≠ 0 := by linarith
  have hBre : (cInner (B z) z).re ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heuler
    exact (mul_ne_zero hl1 (hgne z hz)) heuler
  have hBne : cInner (B z) z ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hBre
    exact hBre rfl
  have hinner : cInner (A z) z = lam * cInner (B z) z := by
    rw [hAB, cInner_smul_left]
  have hlam_eq : lam = cInner (A z) z / cInner (B z) z := (eq_div_iff hBne).mpr hinner.symm
  have hAreal : cInner (A z) z = ((cInner (A z) z).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [(hreal z).1]
  have hBreal : cInner (B z) z = ((cInner (B z) z).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [(hreal z).2]
  have him : lam.im = 0 := by
    rw [hlam_eq, hAreal, hBreal, ← Complex.ofReal_div, Complex.ofReal_im]
  exact ⟨him, mem_ofPred_eq.mpr ⟨z, hz, hBne, hlam_eq⟩⟩

/-- Indefinite Hermitian linear gradient eigenvalue problem showing that when `g` vanishes on a
nonzero vector, non-real eigenvalues can occur and there need not exist any real eigenvalues. -/
theorem cor3_4_complex_eigenvalue_of_vanishing_g :
    let M : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, -1]]
    let N : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![1, 0]]
    let f : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦ (cInner (matMul M z) z).re
    let g : EuclideanSpace ℂ (Fin 2) → ℝ := fun z ↦ (cInner (matMul N z) z).re
    M.IsHermitian ∧ N.IsHermitian ∧ IsUnit N ∧
      IsHomogeneous (matMul M) (matMul N) 1 1 ∧
      IsGradientEigenvalueProblem (matMul M) (matMul N) f g ∧
      (∀ z : EuclideanSpace ℂ (Fin 2),
        (cInner (matMul M z) z).im = 0 ∧ (cInner (matMul N z) z).im = 0) ∧
      (∃ z : EuclideanSpace ℂ (Fin 2), z ≠ 0 ∧ g z = 0) ∧
      Complex.I ∈ finiteSpectrum (matMul M) (matMul N) ∧
      (∀ lam ∈ finiteSpectrum (matMul M) (matMul N), lam.im ≠ 0) := by
  intro M N f g
  have hM : M.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [M]
  have hN : N.IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [N]
  have hNunit : IsUnit N := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = -1 := by
      simp [N]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hM0 : ∀ z : EuclideanSpace ℂ (Fin 2), matMul M z 0 = z 0 := fun z ↦ by
    rw [matMul_apply]
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hM1 : ∀ z : EuclideanSpace ℂ (Fin 2), matMul M z 1 = -z 1 := fun z ↦ by
    rw [matMul_apply]
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hN0 : ∀ z : EuclideanSpace ℂ (Fin 2), matMul N z 0 = z 1 := fun z ↦ by
    rw [matMul_apply]
    simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hN1 : ∀ z : EuclideanSpace ℂ (Fin 2), matMul N z 1 = z 0 := fun z ↦ by
    rw [matMul_apply]
    simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hhom : IsHomogeneous (matMul M) (matMul N) 1 1 := by
    rw [isHomogeneous_iff]
    refine ⟨by norm_num, by norm_num, fun r _ z ↦ ?_⟩
    rw [Real.rpow_one, matMul_smul, matMul_smul]
    exact ⟨rfl, rfl⟩
  have hgrad : IsGradientEigenvalueProblem (matMul M) (matMul N) f g := by
    rw [isGradientEigenvalueProblem_iff]
    refine ⟨differentiable_hermitian_quadForm M, differentiable_hermitian_quadForm N,
      by simp [f], by simp [g],
      fun z ↦ (conjCoGrad_hermitian_quadForm hM z).symm,
      fun z ↦ (conjCoGrad_hermitian_quadForm hN z).symm⟩
  have hreal : ∀ z : EuclideanSpace ℂ (Fin 2),
      (cInner (matMul M z) z).im = 0 ∧ (cInner (matMul N z) z).im = 0 := by
    intro z
    constructor
    · have hconj : conj (cInner (matMul M z) z) = cInner (matMul M z) z := by
        rw [cInner_conj, cInner_matMul_right, hM.eq]
      have him := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him
      linarith
    · have hconj : conj (cInner (matMul N z) z) = cInner (matMul N z) z := by
        rw [cInner_conj, cInner_matMul_right, hN.eq]
      have him := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him
      linarith
  have hvan : ∃ z : EuclideanSpace ℂ (Fin 2), z ≠ 0 ∧ g z = 0 := by
    set e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    refine ⟨e₀, ?_, ?_⟩
    · intro h0
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h0
      simp [e₀] at h
    · simp only [g, cInner_eq_sum, Fin.sum_univ_two]
      rw [hN0, hN1]
      simp [e₀]
  have hI : Complex.I ∈ finiteSpectrum (matMul M) (matMul N) := by
    rw [mem_finiteSpectrum_iff]
    set z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![Complex.I, (1 : ℂ)]
    refine ⟨z, ?_, ?_⟩
    · intro h0
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) h0
      simp [z] at h
    · ext i
      fin_cases i
      · change matMul M z 0 = Complex.I * matMul N z 0
        rw [hM0, hN0]
        simp [z]
      · change matMul M z 1 = Complex.I * matMul N z 1
        rw [hM1, hN1]
        simp [z]
  have hnoreal : ∀ lam ∈ finiteSpectrum (matMul M) (matMul N), lam.im ≠ 0 := by
    intro lam hlam him
    rcases mem_finiteSpectrum_iff.mp hlam with ⟨z, hz, hAB⟩
    have h0 : z 0 = lam * z 1 := by
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hAB
      change matMul M z 0 = lam * matMul N z 0 at h
      rwa [hM0, hN0] at h
    have h1 : -z 1 = lam * z 0 := by
      have h := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hAB
      change matMul M z 1 = lam * matMul N z 1 at h
      rwa [hM1, hN1] at h
    have hsq : (lam ^ 2 + 1) * z 1 = 0 := by
      linear_combination -h1 - lam * h0
    rcases mul_eq_zero.mp hsq with hlam2 | hz1
    · have hreal_lam : lam = (lam.re : ℂ) := by
        apply Complex.ext
        · simp
        · simp [him]
      rw [hreal_lam] at hlam2
      have hre := congrArg Complex.re hlam2
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re, ← Complex.ofReal_pow,
        Complex.ofReal_re] at hre
      nlinarith [sq_nonneg lam.re]
    · have hz0 : z 0 = 0 := by
        rw [hz1, mul_zero] at h0
        exact h0
      apply hz
      ext i
      fin_cases i
      · exact hz0
      · exact hz1
  exact ⟨hM, hN, hNunit, hhom, hgrad, hreal, hvan, hI, hnoreal⟩

/-! ### Examples: homogenized linear systems, Gross–Pitaevskii, and `ℝ`-linear systems -/

/-- Homogenizing a nonsingular linear system `M z = b` (`b ≠ 0`) as `M z = λ ‖z‖ b` yields a
`(1, 1)`-homogeneous problem whose spectrum is the circle of radius `‖M⁻¹ b‖⁻¹` and whose
eigenvectors are all nonzero scalar multiples of `M⁻¹ b`. -/
theorem example4_linear_system_homogenized
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M)
    {b : EuclideanSpace ℂ (Fin n)} (hb : b ≠ 0) :
    let A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := matMul M
    let B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
      fun z ↦ ((‖z‖ : ℝ) : ℂ) • b
    IsHomogeneous A B 1 1 ∧
      finiteSpectrum A B = {lam : ℂ | ‖lam‖ = (‖matMul M⁻¹ b‖)⁻¹} ∧
      (∀ (lam : ℂ) (z : EuclideanSpace ℂ (Fin n)),
        IsEigenvector A B lam z ↔
          ∃ α : ℂ, α ≠ 0 ∧ z = α • matMul M⁻¹ b ∧
            lam = α / ((‖α‖ : ℂ) * (‖matMul M⁻¹ b‖ : ℂ))) := by
  intro A B
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hMiM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  set x : EuclideanSpace ℂ (Fin n) := matMul M⁻¹ b
  have hMx : matMul M x = b := by
    simp only [x, ← matMul_mul, hMM, one_matMul]
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, matMul_zero] at hMx
    exact hb hMx.symm
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  have hhom : IsHomogeneous A B 1 1 := by
    rw [isHomogeneous_iff']
    refine ⟨by norm_num, by norm_num, fun r hr z ↦ ?_⟩
    simp only [A, B, Real.rpow_one, matMul_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, smul_smul, Complex.ofReal_mul, and_self]
  have heig : ∀ (lam : ℂ) (z : EuclideanSpace ℂ (Fin n)),
      IsEigenvector A B lam z ↔
        ∃ α : ℂ, α ≠ 0 ∧ z = α • x ∧ lam = α / ((‖α‖ : ℂ) * (‖x‖ : ℂ)) := by
    intro lam z
    rw [isEigenvector_iff]
    constructor
    · rintro ⟨hz, hAB⟩
      simp only [A, B, smul_smul] at hAB
      set α : ℂ := lam * ((‖z‖ : ℝ) : ℂ)
      have hz_eq : z = α • x := by
        have h1 := congrArg (matMul M⁻¹) hAB
        simp only [← matMul_mul, hMiM, one_matMul, matMul_smul] at h1
        exact h1
      have hα0 : α ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hz_eq
        exact hz hz_eq
      have hzn : ‖z‖ = ‖α‖ * ‖x‖ := by
        rw [hz_eq, norm_smul]
      have hzn_ne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hlam_eq : lam = α / ((‖α‖ : ℂ) * (‖x‖ : ℂ)) := by
        have hden : ((‖α‖ : ℂ) * (‖x‖ : ℂ)) = ((‖z‖ : ℝ) : ℂ) := by
          rw [hzn, Complex.ofReal_mul]
        rw [hden]
        exact (mul_div_cancel_right₀ lam hzn_ne).symm
      exact ⟨α, hα0, hz_eq, hlam_eq⟩
    · rintro ⟨α, hα0, rfl, rfl⟩
      have hz0 : α • x ≠ 0 := smul_ne_zero hα0 hx0
      refine ⟨hz0, ?_⟩
      simp only [A, B, matMul_smul, hMx, norm_smul, smul_smul]
      congr 1
      have hden : ((‖α‖ : ℂ) * (‖x‖ : ℂ)) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα0))
          (Complex.ofReal_ne_zero.mpr hxn)
      rw [Complex.ofReal_mul, div_mul_cancel₀ _ hden]
  have hspec : finiteSpectrum A B = {lam : ℂ | ‖lam‖ = ‖x‖⁻¹} := by
    ext lam
    simp only [mem_finiteSpectrum_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hAB⟩
      rcases (heig lam z).mp (isEigenvector_iff.mpr ⟨hz, hAB⟩) with ⟨α, hα0, _, rfl⟩
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg α), Real.norm_of_nonneg (norm_nonneg x)]
      have hαn : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα0
      field_simp [hαn, hxn]
    · intro hnorm
      have hlam0 : lam ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hnorm
        exact (inv_ne_zero hxn) hnorm.symm
      refine ⟨lam • x, ?_⟩
      have h1 : (‖lam‖ : ℂ) * (‖x‖ : ℂ) = 1 := by
        rw [hnorm, ← Complex.ofReal_mul, inv_mul_cancel₀ hxn, Complex.ofReal_one]
      exact isEigenvector_iff.mp
        ((heig lam (lam • x)).mpr ⟨lam, hlam0, rfl, by rw [h1, div_one]⟩)
  exact ⟨hhom, hspec, heig⟩

/-- For a Hermitian matrix `M`, the linear system `2 M z = λ b` is the gradient eigenvalue
problem associated to `f z = Re (M z, z)` and `g z = Re (b, z)`. -/
theorem example5_hermitian_linear_system
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (b : EuclideanSpace ℂ (Fin n)) :
    let f : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ (cInner (matMul M z) z).re
    let g : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ (cInner b z).re
    (∀ z, conjCoGrad f z = matMul M z) ∧
      (∀ z, conjCoGrad g z = (2 : ℂ)⁻¹ • b) ∧
      (∀ (lam : ℂ) (z : EuclideanSpace ℂ (Fin n)),
        conjCoGrad f z = lam • conjCoGrad g z ↔ matMul ((2 : ℂ) • M) z = lam • b) := by
  intro f g
  have hf : ∀ z, conjCoGrad f z = matMul M z := conjCoGrad_hermitian_quadForm hM
  have hg : ∀ z, conjCoGrad g z = (2 : ℂ)⁻¹ • b := conjCoGrad_re_cInner b
  refine ⟨hf, hg, fun lam z ↦ ?_⟩
  rw [hf z, hg z, smul_matMul, smul_smul]
  constructor
  · intro h
    rw [h, smul_smul]
    congr 1
    ring
  · intro h
    have h2 : ((2 : ℂ)⁻¹) • ((2 : ℂ) • matMul M z) = ((2 : ℂ)⁻¹) • (lam • b) :=
      congrArg ((2 : ℂ)⁻¹ • ·) h
    rw [smul_smul, smul_smul] at h2
    simpa [mul_comm] using h2

private lemma hasFDerivAt_norm_coord_pow_four (i : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y i‖ ^ 4)
      ((4 * ‖z i‖ ^ 2) •
        (Complex.reCLM.comp
          ((innerSL ℂ (EuclideanSpace.single i (z i))).restrictScalars ℝ))) z := by
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((innerSL ℂ (EuclideanSpace.single i (z i))).restrictScalars ℝ)
  have hL : ∀ h : EuclideanSpace ℂ (Fin n), L h = (z i * conj (h i)).re := by
    intro h
    simp only [L, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]
    rw [← cInner_def, ← cInner_conj (EuclideanSpace.single i (z i)) h, Complex.conj_re,
      cInner_eq_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y i‖ ^ 2) ((2 : ℝ) • L) z := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : (fun h : EuclideanSpace ℂ (Fin n) ↦
        ‖(z + h) i‖ ^ 2 - ‖z i‖ ^ 2 - ((2 : ℝ) • L) h) = fun h ↦ ‖h i‖ ^ 2 := by
      ext h
      rw [smul_apply, smul_eq_mul, hL h]
      have h1 : ((‖(z + h) i‖ ^ 2 : ℝ) : ℂ) = (z i + h i) * conj (z i + h i) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rfl
      have h2 : ((‖z i‖ ^ 2 : ℝ) : ℂ) = z i * conj (z i) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h3 : ((‖h i‖ ^ 2 : ℝ) : ℂ) = h i * conj (h i) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re h1
      have hre2 := congrArg Complex.re h2
      have hre3 := congrArg Complex.re h3
      simp only [Complex.ofReal_re, map_add, add_mul, mul_add, Complex.add_re] at hre hre2 hre3
      have hsym : (h i * conj (z i)).re = (z i * conj (h i)).re := by
        rw [← Complex.conj_re (z i * conj (h i)), map_mul, starRingEnd_self_apply, mul_comm]
      linarith
    rw [hrem]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    refine Metric.eventually_nhds_iff.mpr ⟨c, hc, fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h i‖), sq]
    have hle : ‖h i‖ ≤ ‖h‖ := PiLp.norm_apply_le h i
    calc
      ‖h i‖ * ‖h i‖ ≤ ‖h‖ * ‖h‖ := mul_le_mul hle hle (norm_nonneg _) (norm_nonneg _)
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  have hfour : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ (‖y i‖ ^ 2) ^ 2)
      ((2 * ‖z i‖ ^ 2) • ((2 : ℝ) • L)) z := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ‖z i‖ ^ 2) (‖z i‖ ^ 2) := by
      simpa [pow_one] using hasDerivAt_pow 2 (‖z i‖ ^ 2)
    exact hpow.comp_hasFDerivAt z hsq
  convert hfour using 1
  · ext y
    ring
  · rw [smul_smul]
    congr 1
    ring

private lemma conjCoGrad_sum_norm_pow_four (z : EuclideanSpace ℂ (Fin n)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℂ (Fin n) ↦ ∑ i : Fin n, ‖y i‖ ^ 4) z ∧
      conjCoGrad (fun y : EuclideanSpace ℂ (Fin n) ↦ ∑ i : Fin n, ‖y i‖ ^ 4) z =
        (2 : ℂ) • pPowerVec 4 z z := by
  have hsum : HasFDerivAt (fun y : EuclideanSpace ℂ (Fin n) ↦ ∑ i : Fin n, ‖y i‖ ^ 4)
      (∑ i : Fin n, (4 * ‖z i‖ ^ 2) •
        (Complex.reCLM.comp
          ((innerSL ℂ (EuclideanSpace.single i (z i))).restrictScalars ℝ))) z :=
    HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_norm_coord_pow_four i z
  refine ⟨hsum.differentiableAt, ?_⟩
  apply conjCoGrad_eq_of_fderiv hsum.differentiableAt
  intro h
  rw [hsum.fderiv, sum_apply, cInner_smul_left, cInner_eq_sum]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.reCLM_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
    smul_eq_mul, pPowerVec_apply, show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two]
  have hre : ((2 : ℂ) * ∑ i : Fin n, ((‖z i‖ ^ 2 : ℝ) : ℂ) * z i * conj (h i)).re =
      2 * ∑ i : Fin n, ‖z i‖ ^ 2 * (z i * conj (h i)).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, Complex.re_ofReal_mul]
  rw [hre, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : (inner ℂ (EuclideanSpace.single i (z i)) h).re = (z i * conj (h i)).re := by
    rw [← cInner_def, ← cInner_conj (EuclideanSpace.single i (z i)) h, Complex.conj_re,
      cInner_eq_sum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hcoord]
  ring

private lemma differentiable_norm_sq :
    Differentiable ℝ (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2) := by
  have hfun : (fun y : EuclideanSpace ℂ (Fin n) ↦ ‖y‖ ^ 2) =
      fun y ↦ (cInner (matMul (1 : Matrix (Fin n) (Fin n) ℂ) y) y).re := by
    ext y
    simp [-Complex.ofReal_pow]
  rw [hfun]
  exact differentiable_hermitian_quadForm 1

/-- The discretized Gross–Pitaevskii problem `M z + β (|z|² ∘ z) = λ z` (with `M` Hermitian) is a
non-homogeneous gradient eigenvalue problem whose Euler trial quotient fails to recover `f / g`
whenever `z ≠ 0` and `β ≠ 0`, and whose scaled residual along any eigenvector `z₁` of `M`
vanishes as `r → 0⁺`. -/
theorem example6_gross_pitaevskii
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (β : ℝ) :
    let A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
      fun z ↦ matMul M z + (β : ℂ) • pPowerVec 4 z z
    let B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) := fun z ↦ z
    let f : EuclideanSpace ℂ (Fin n) → ℝ :=
      fun z ↦ (cInner (matMul M z) z).re + (β / 2) * ∑ i : Fin n, ‖z i‖ ^ 4
    let g : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ 2
    IsGradientEigenvalueProblem A B f g ∧
      (∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 → β ≠ 0 →
        (cInner (A z) z).re / (cInner (B z) z).re ≠ f z / g z) ∧
      (∀ (lam₁ : ℂ) (z₁ : EuclideanSpace ℂ (Fin n)),
        matMul M z₁ = lam₁ • z₁ →
        Tendsto
          (fun r : ℝ ↦ ((r : ℂ)⁻¹) • (A ((r : ℂ) • z₁) - lam₁ • ((r : ℂ) • z₁)))
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) := by
  intro A B f g
  have hdiff4 : Differentiable ℝ (fun y : EuclideanSpace ℂ (Fin n) ↦ ∑ i : Fin n, ‖y i‖ ^ 4) :=
    fun z ↦ (conjCoGrad_sum_norm_pow_four z).1
  have hgrad : IsGradientEigenvalueProblem A B f g := by
    rw [isGradientEigenvalueProblem_iff]
    refine ⟨(differentiable_hermitian_quadForm M).add (hdiff4.const_mul (β / 2)),
      differentiable_norm_sq, by simp [f], by simp [g], ?_, ?_⟩
    · intro z
      have h1 := conjCoGrad_add (differentiable_hermitian_quadForm M z)
        ((hdiff4 z).const_mul (β / 2))
      have h2 := conjCoGrad_const_mul (β / 2) (hdiff4 z)
      rw [show conjCoGrad f z = conjCoGrad (fun y ↦ (cInner (matMul M y) y).re +
          (β / 2) * ∑ i : Fin n, ‖y i‖ ^ 4) z from rfl, h1, h2,
        conjCoGrad_hermitian_quadForm hM z, (conjCoGrad_sum_norm_pow_four z).2, smul_smul]
      simp only [A]
      congr 2
      push_cast
      ring
    · intro z
      exact (conjCoGrad_norm_sq z).symm
  have hfail : ∀ z : EuclideanSpace ℂ (Fin n), z ≠ 0 → β ≠ 0 →
      (cInner (A z) z).re / (cInner (B z) z).re ≠ f z / g z := by
    intro z hz hβ heq
    have hp4 : cInner (pPowerVec 4 z z) z = ((∑ i : Fin n, ‖z i‖ ^ 4 : ℝ) : ℂ) := by
      rw [cInner_eq_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [pPowerVec_apply, show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two]
      have hmul : z i * conj (z i) = ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_assoc, hmul, ← Complex.ofReal_mul]
      congr 1
      ring
    have hAinner : (cInner (A z) z).re =
        (cInner (matMul M z) z).re + β * ∑ i : Fin n, ‖z i‖ ^ 4 := by
      simp only [A, cInner_add_left, cInner_smul_left, hp4, Complex.add_re,
        Complex.re_ofReal_mul, Complex.ofReal_re]
    have hBinner : (cInner (B z) z).re = g z := by
      simp [B, g, -Complex.ofReal_pow]
    have hgpos : 0 < g z := by
      simp only [g]
      exact pow_pos (norm_pos_iff.mpr hz) 2
    rw [hBinner] at heq
    have hnum : (cInner (A z) z).re = f z := by
      have h := congrArg (· * g z) heq
      rwa [div_mul_cancel₀ _ hgpos.ne', div_mul_cancel₀ _ hgpos.ne'] at h
    have hsumpos : 0 < ∑ i : Fin n, ‖z i‖ ^ 4 := by
      have hex : ∃ i : Fin n, z i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hz (by ext i; exact hall i)
      rcases hex with ⟨i₀, hi₀⟩
      exact Finset.sum_pos' (fun i _ ↦ by positivity)
        ⟨i₀, Finset.mem_univ i₀, pow_pos (norm_pos_iff.mpr hi₀) 4⟩
    have hdiff : (β / 2) * ∑ i : Fin n, ‖z i‖ ^ 4 = 0 := by
      simp only [f] at hnum
      linarith
    rcases mul_eq_zero.mp hdiff with hβ2 | hsum0
    · exact hβ (by linarith)
    · exact hsumpos.ne' hsum0
  have hlim : ∀ (lam₁ : ℂ) (z₁ : EuclideanSpace ℂ (Fin n)),
      matMul M z₁ = lam₁ • z₁ →
      Tendsto
        (fun r : ℝ ↦ ((r : ℂ)⁻¹) • (A ((r : ℂ) • z₁) - lam₁ • ((r : ℂ) • z₁)))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    intro lam₁ z₁ hMz₁
    let w : EuclideanSpace ℂ (Fin n) := (β : ℂ) • pPowerVec 4 z₁ z₁
    have hconst : Tendsto (fun r : ℝ ↦ ((r ^ 2 : ℝ) : ℂ) • w) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      have h0 : ((0 ^ 2 : ℝ) : ℂ) • w = 0 := by simp
      rw [← h0]
      exact (((Complex.continuous_ofReal.comp (continuous_pow 2)).smul
        continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    refine hconst.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ ?_)
    have hrpos : 0 < r := hr
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    have hscale : pPowerVec 4 ((r : ℂ) • z₁) ((r : ℂ) • z₁) =
        ((r ^ 3 : ℝ) : ℂ) • pPowerVec 4 z₁ z₁ := by
      ext i
      simp only [pPowerVec_apply, PiLp.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hrpos.le,
        show (4 : ℝ) - 2 = 2 by norm_num, Real.rpow_two]
      push_cast
      ring
    have hlin : matMul M ((r : ℂ) • z₁) = lam₁ • ((r : ℂ) • z₁) := by
      rw [matMul_smul, hMz₁, smul_comm]
    simp only [A, w, hlin, add_sub_cancel_left, hscale, smul_smul]
    congr 1
    push_cast
    field_simp [hrc]
  exact ⟨hgrad, hfail, hlim⟩

/-- For any complex skew-symmetric matrix `T` (`Tᵀ = -T`), the quadratic expression
`(T z̄, z)` vanishes identically on `ℂⁿ`. -/
theorem cInner_matMul_skewSymmetric_starVec
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : Tᵀ = -T) (z : EuclideanSpace ℂ (Fin n)) :
    cInner (matMul T (starVec z)) z = 0 := by
  have hsum : cInner (matMul T (starVec z)) z =
      ∑ i : Fin n, ∑ j : Fin n, T i j * conj (z j) * conj (z i) := by
    rw [cInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [matMul_apply, Matrix.mulVec, dotProduct, starVec_apply, Finset.sum_mul]
  have hneg : cInner (matMul T (starVec z)) z = -cInner (matMul T (starVec z)) z := by
    conv_lhs => rw [hsum, Finset.sum_comm]
    conv_rhs => rw [hsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : T j i = -T i j := by
      have h := congrFun (congrFun hT i) j
      simpa [Matrix.transpose_apply] using h
    rw [hij]
    ring
  have h2 : (2 : ℂ) * cInner (matMul T (starVec z)) z = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Helper: empty spectrum for `M z + T z̄ = λ z` under `‖T⁻¹‖ * ‖M‖ < 1`. -/
private lemma example7_empty_spectrum_aux
    {M T : Matrix (Fin n) (Fin n) ℂ}
    (hT : Tᵀ = -T) (hTunit : IsUnit T)
    (hnorm : ‖(Matrix.toEuclideanLin T⁻¹).toContinuousLinearMap‖ *
      ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ < 1) :
    finiteSpectrum (fun z ↦ matMul M z + matMul T (starVec z)) id = ∅ := by
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hTunit
  have hTiT : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T hdet
  ext lam
  simp only [mem_finiteSpectrum_iff, id_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro z hz hAB
  set v : EuclideanSpace ℂ (Fin n) := matMul M z - lam • z
  have hv_eq : v = -matMul T (starVec z) := by
    simp only [v]
    rw [← hAB]
    abel
  have horth : cInner v z = 0 := by
    rw [hv_eq, ← neg_one_smul ℂ, cInner_smul_left, neg_one_mul,
      cInner_matMul_skewSymmetric_starVec hT z, neg_zero]
  have hpyth : ‖matMul M z‖ ^ 2 = ‖v‖ ^ 2 + ‖lam • z‖ ^ 2 := by
    have hdecomp : matMul M z = v + lam • z := by
      simp only [v]
      abel
    have hinner : cInner (v + lam • z) (v + lam • z) =
        ((‖v‖ ^ 2 + ‖lam • z‖ ^ 2 : ℝ) : ℂ) := by
      rw [cInner_add_left, cInner_add_right, cInner_add_right,
        cInner_smul_right, cInner_smul_left, cInner_self, cInner_self,
        horth, ← cInner_conj v z, horth, map_zero]
      simp
    have h1 : ((‖matMul M z‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 + ‖lam • z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← cInner_self, hdecomp, hinner]
    exact Complex.ofReal_injective h1
  have hTv_le_M : ‖matMul T (starVec z)‖ ≤ ‖matMul M z‖ := by
    have hsq : ‖matMul T (starVec z)‖ ^ 2 ≤ ‖matMul M z‖ ^ 2 := by
      have hvn : ‖v‖ = ‖matMul T (starVec z)‖ := by rw [hv_eq, norm_neg]
      rw [hpyth, hvn]
      linarith [sq_nonneg ‖lam • z‖]
    nlinarith [norm_nonneg (matMul T (starVec z)), norm_nonneg (matMul M z)]
  have hstar : matMul T⁻¹ (matMul T (starVec z)) = starVec z := by
    rw [← matMul_mul, hTiT, one_matMul]
  have hop : ∀ (K : Matrix (Fin n) (Fin n) ℂ) (w : EuclideanSpace ℂ (Fin n)),
      ‖matMul K w‖ ≤ ‖(Matrix.toEuclideanLin K).toContinuousLinearMap‖ * ‖w‖ := by
    intro K w
    rw [matMul_def, ← LinearMap.coe_toContinuousLinearMap' (Matrix.toEuclideanLin K)]
    exact (Matrix.toEuclideanLin K).toContinuousLinearMap.le_opNorm w
  have hchain : ‖z‖ ≤
      ‖(Matrix.toEuclideanLin T⁻¹).toContinuousLinearMap‖ *
        ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ * ‖z‖ := by
    calc
      ‖z‖ = ‖starVec z‖ := (norm_starVec z).symm
      _ = ‖matMul T⁻¹ (matMul T (starVec z))‖ := by rw [hstar]
      _ ≤ ‖(Matrix.toEuclideanLin T⁻¹).toContinuousLinearMap‖ * ‖matMul T (starVec z)‖ :=
        hop T⁻¹ _
      _ ≤ ‖(Matrix.toEuclideanLin T⁻¹).toContinuousLinearMap‖ * ‖matMul M z‖ :=
        mul_le_mul_of_nonneg_left hTv_le_M (norm_nonneg _)
      _ ≤ ‖(Matrix.toEuclideanLin T⁻¹).toContinuousLinearMap‖ *
          (‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left (hop M z) (norm_nonneg _)
      _ = ‖(Matrix.toEuclideanLin T⁻¹).toContinuousLinearMap‖ *
          ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ * ‖z‖ := by ring
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  nlinarith

/-- For a Hermitian matrix `M` and an invertible skew-symmetric matrix `T` with
`‖T⁻¹‖ * ‖M‖ < 1`, the `ℝ`-linear eigenvalue problem `M z + T z̄ = λ z` has empty finite
spectrum, while its Euler trial quotient equals `Re (M z, z) / ‖z‖²`, whose associated gradient
eigenvalue problem is `M z = λ z`. -/
theorem example7_r_linear_empty_spectrum
    {M T : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (hT : Tᵀ = -T) (hTunit : IsUnit T)
    (hnorm : ‖(Matrix.toEuclideanLin T⁻¹).toContinuousLinearMap‖ *
      ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ < 1) :
    let A : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n) :=
      fun z ↦ matMul M z + matMul T (starVec z)
    let f : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ (cInner (matMul M z) z).re
    let g : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ 2
    finiteSpectrum A id = ∅ ∧
      (∀ z : EuclideanSpace ℂ (Fin n),
        (cInner (A z) z).re / (cInner z z).re = f z / g z) ∧
      IsGradientEigenvalueProblem (matMul M) id f g := by
  intro A f g
  refine ⟨example7_empty_spectrum_aux hT hTunit hnorm, ?_, ?_⟩
  · intro z
    simp [A, f, g, cInner_matMul_skewSymmetric_starVec hT z, -Complex.ofReal_pow]
  · rw [isGradientEigenvalueProblem_iff]
    exact ⟨differentiable_hermitian_quadForm M, differentiable_norm_sq, by simp [f], by simp [g],
      fun z ↦ (conjCoGrad_hermitian_quadForm hM z).symm,
      fun z ↦ (conjCoGrad_norm_sq z).symm⟩

end

end Papers.arxiv_2211_06051
