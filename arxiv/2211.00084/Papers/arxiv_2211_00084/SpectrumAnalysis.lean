module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando V. Ravelo, Pedro S. Peixoto,
   Martin Schreiber, "An explicit exponential time integrator based on Faber polynomials and its
   application to seismic wave modelling", arXiv:2211.00084, https://arxiv.org/abs/2211.00084.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.FaberEllipse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2211_00084.PMLDamping

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Discrete Operator Spectrum Analysis and Optimal Enclosing Ellipse (Section 4)

Formalization of the spectral analysis and enclosing-ellipse construction from Section 4 of
Ravelo, Peixoto, and Schreiber (`arXiv:2211.00084`), proved under
standard Lean axioms:

1. **Real matrix conjugation symmetry**: `spectrum_conj_iff_of_real`, `mem_spectrum_conj_of_real`,
   and `spectrum_subset_closedFaberEllipse_of_nonneg_im`.
2. **Continuum 1D 1SD Fourier symbol**: `continuumAcoustic1SDSymbol`,
   `det_sub_continuumAcoustic1SDSymbol`, `spectrum_continuumAcoustic1SDSymbol`
   ($\{0, -\beta \pm i c k\}$), eigenvectors, and `acoustic1SDSpatialOp_planeWave`.
3. **Spectral box bounds**: `pmlBetaMax` bridged to
   `pmlDamping1D`, `closedRect`, `continuumAcoustic1SDSymbol_mem_box`, linear scaling in
   `cMax / dx`, and zero-damping reduction.
4. **Rectangle-to-ellipse enclosure & capacity optimality**:
   `closedRect_subset_closedFaberEllipse_iff`, $\sqrt{2}$ ellipse (`sqrt2EllipseA`,
   `sqrt2EllipseB`), capacity-optimal ellipse (`optimalEllipseA`, `optimalEllipseB`,
   `optimalEllipse_minimal_sum`, `faberCapacity_optimalEllipse_le`), continuum 1SD enclosure,
   and positive/negative witnesses.

## Source correspondence

* `manuscript_Faber_polynomials.tex`:
  Section 4, Section 4.1 (`\label{sec_spectrum_prop}`, ll. 612–668), Section 4.2 (ll. 670–710),
  Section 4.3 (ll. 712–734), and Section 4.4 (ll. 736–742).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2211_00084

open Complex (I)

/-! ### Real Matrix Spectrum Conjugation Symmetry -/

section ConjugationSymmetry

private theorem isUnit_map_conj_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : IsUnit (M.map (starRingEnd ℂ)) ↔ IsUnit M := by
  have hfwd : ∀ A : Matrix n n ℂ, IsUnit A → IsUnit (A.map (starRingEnd ℂ)) := by
    rintro A ⟨u, rfl⟩
    refine ⟨⟨u.val.map (starRingEnd ℂ), u.inv.map (starRingEnd ℂ), ?_, ?_⟩, rfl⟩
    · rw [← Matrix.map_mul, u.val_inv, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, u.inv_val, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  refine ⟨fun h ↦ ?_, hfwd M⟩
  have h2 := hfwd (M.map (starRingEnd ℂ)) h
  rwa [show (M.map (starRingEnd ℂ)).map (starRingEnd ℂ) = M by
    ext i j; exact Complex.conj_conj (M i j)] at h2

private theorem map_conj_sub_ofReal {n : Type*} [DecidableEq n] (H : Matrix n n ℝ) (ζ : ℂ) :
    (ζ • (1 : Matrix n n ℂ) - H.map Complex.ofReal).map (starRingEnd ℂ) =
      (star ζ) • (1 : Matrix n n ℂ) - H.map Complex.ofReal := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, map_sub, map_mul, Complex.conj_ofReal]
  by_cases hij : i = j <;> simp [hij]

/-- The complex spectrum of a finite real matrix is invariant under complex conjugation. -/
theorem spectrum_conj_iff_of_real {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (ζ : ℂ) :
    star ζ ∈ spectrum ℂ (H.map Complex.ofReal) ↔ ζ ∈ spectrum ℂ (H.map Complex.ofReal) := by
  rw [spectrum.mem_iff, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one (R := ℂ) (A := Matrix n n ℂ),
    Algebra.algebraMap_eq_smul_one (R := ℂ) (A := Matrix n n ℂ),
    ← map_conj_sub_ofReal H ζ, isUnit_map_conj_iff]

/-- If `ζ` belongs to the complex spectrum of a real matrix, so does its conjugate `star ζ`. -/
theorem mem_spectrum_conj_of_real {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} {ζ : ℂ} (hζ : ζ ∈ spectrum ℂ (H.map Complex.ofReal)) :
    star ζ ∈ spectrum ℂ (H.map Complex.ofReal) :=
  (spectrum_conj_iff_of_real H ζ).mpr hζ

/-- Any real-centered closed Faber ellipse is symmetric with respect to complex conjugation. -/
theorem star_mem_closedFaberEllipse_iff {d a b : ℝ} {z : ℂ} :
    star z ∈ Complex.closedFaberEllipse (d : ℂ) a b ↔
      z ∈ Complex.closedFaberEllipse (d : ℂ) a b := by
  rw [Complex.mem_closedFaberEllipse_iff, Complex.mem_closedFaberEllipse_iff]
  have hre : (star z - (d : ℂ)).re = (z - (d : ℂ)).re := by
    simp [Complex.sub_re, Complex.conj_re]
  have him : (star z - (d : ℂ)).im = -(z - (d : ℂ)).im := by
    simp [Complex.sub_im, Complex.conj_im]
  rw [hre, him, neg_div, neg_sq]

/-- For a real matrix `H`, upper-half-plane spectrum containment in a real-centered Faber
ellipse implies full spectrum containment. -/
theorem spectrum_subset_closedFaberEllipse_of_nonneg_im {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} {d a b : ℝ}
    (h : spectrum ℂ (H.map Complex.ofReal) ∩ {z : ℂ | 0 ≤ z.im} ⊆
      Complex.closedFaberEllipse (d : ℂ) a b) :
    spectrum ℂ (H.map Complex.ofReal) ⊆ Complex.closedFaberEllipse (d : ℂ) a b := by
  intro ζ hζ
  by_cases him : 0 ≤ ζ.im
  · exact h ⟨hζ, him⟩
  · push Not at him
    have hconj_im : 0 ≤ (star ζ).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
    exact star_mem_closedFaberEllipse_iff.mp (h ⟨mem_spectrum_conj_of_real hζ, hconj_im⟩)

end ConjugationSymmetry

/-! ### Continuous 1D 1SD Fourier Symbol Operator -/

section ContinuumSymbol

/-- Fourier symbol matrix of the 1D 1SD acoustic PML system at wave speed `c`, damping
coefficient `β`, and wavenumber `k`. -/
def continuumAcoustic1SDSymbol (c β k : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of
    ![![0, (c : ℂ) ^ 2 * I * (k : ℂ), -((c : ℂ) ^ 2)],
      ![I * (k : ℂ), -(β : ℂ), 0],
      ![0, (β : ℂ) * I * (k : ℂ), -(β : ℂ)]]

/-- Definitional expansion of `continuumAcoustic1SDSymbol`. -/
theorem continuumAcoustic1SDSymbol_def (c β k : ℝ) :
    continuumAcoustic1SDSymbol c β k =
      Matrix.of
        ![![0, (c : ℂ) ^ 2 * I * (k : ℂ), -((c : ℂ) ^ 2)],
          ![I * (k : ℂ), -(β : ℂ), 0],
          ![0, (β : ℂ) * I * (k : ℂ), -(β : ℂ)]] := rfl

/-- Entrywise evaluation of `continuumAcoustic1SDSymbol`. -/
@[simp, grind =]
theorem continuumAcoustic1SDSymbol_apply (c β k : ℝ) (i j : Fin 3) :
    continuumAcoustic1SDSymbol c β k i j =
      ![![0, (c : ℂ) ^ 2 * I * (k : ℂ), -((c : ℂ) ^ 2)],
        ![I * (k : ℂ), -(β : ℂ), 0],
        ![0, (β : ℂ) * I * (k : ℂ), -(β : ℂ)]] i j := rfl

/-- Characteristic polynomial `det (z I - S(c, β, k)) = z ((z + β)^2 + (c k)^2)`. -/
theorem det_sub_continuumAcoustic1SDSymbol (c β k : ℝ) (z : ℂ) :
    Matrix.det (z • (1 : Matrix (Fin 3) (Fin 3) ℂ) - continuumAcoustic1SDSymbol c β k) =
      z * ((z + (β : ℂ)) ^ 2 + ((c * k : ℝ) : ℂ) ^ 2) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    continuumAcoustic1SDSymbol_def, Matrix.of_apply]
  norm_num [Fin.isValue]; ring_nf; simp only [Complex.I_sq]; ring

/-- Membership characterization for the spectrum of `continuumAcoustic1SDSymbol c β k`. -/
@[simp, grind =]
theorem mem_spectrum_continuumAcoustic1SDSymbol_iff (c β k : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (continuumAcoustic1SDSymbol c β k) ↔
      z = 0 ∨ z = -(β : ℂ) + ((c * k : ℝ) : ℂ) * I ∨
        z = -(β : ℂ) - ((c * k : ℝ) : ℂ) * I := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_sub_continuumAcoustic1SDSymbol]
  have hfac : z * ((z + (β : ℂ)) ^ 2 + ((c * k : ℝ) : ℂ) ^ 2) =
      z * ((z - (-(β : ℂ) + ((c * k : ℝ) : ℂ) * I)) *
        (z - (-(β : ℂ) - ((c * k : ℝ) : ℂ) * I))) := by
    ring_nf; simp only [Complex.I_sq]; ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Exact spectrum `{0, -β + i c k, -β - i c k}` of `continuumAcoustic1SDSymbol c β k`. -/
theorem spectrum_continuumAcoustic1SDSymbol (c β k : ℝ) :
    spectrum ℂ (continuumAcoustic1SDSymbol c β k) =
      {0, -(β : ℂ) + ((c * k : ℝ) : ℂ) * I, -(β : ℂ) - ((c * k : ℝ) : ℂ) * I} := by
  ext z; simp [mem_spectrum_continuumAcoustic1SDSymbol_iff]

/-- Explicit eigenvector identities for eigenvalues `0` and `-β ± i c k` of
`continuumAcoustic1SDSymbol c β k`. -/
theorem continuumAcoustic1SDSymbol_eigenvectors (c β k : ℝ) :
    continuumAcoustic1SDSymbol c β k *ᵥ ![(β : ℂ), I * (k : ℂ), -((k : ℂ) ^ 2)] = 0 ∧
    continuumAcoustic1SDSymbol c β k *ᵥ ![(c : ℂ) ^ 2, (c : ℂ), (β : ℂ)] =
      (-(β : ℂ) + ((c * k : ℝ) : ℂ) * I) • ![(c : ℂ) ^ 2, (c : ℂ), (β : ℂ)] ∧
    continuumAcoustic1SDSymbol c β k *ᵥ ![-((c : ℂ) ^ 2), (c : ℂ), -(β : ℂ)] =
      (-(β : ℂ) - ((c * k : ℝ) : ℂ) * I) • ![-((c : ℂ) ^ 2), (c : ℂ), -(β : ℂ)] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Spatial differential operator of the 1D 1SD acoustic PML system acting on `(u, v, w)`. -/
def acoustic1SDSpatialOp (c β : ℝ → ℝ) (u v w : ℝ → ℂ) (x : ℝ) : Fin 3 → ℂ :=
  ![(c x : ℂ) ^ 2 * (deriv v x - w x), deriv u x - (β x : ℂ) * v x,
    (β x : ℂ) * (deriv v x - w x)]

/-- Definitional expansion of `acoustic1SDSpatialOp`. -/
theorem acoustic1SDSpatialOp_def (c β : ℝ → ℝ) (u v w : ℝ → ℂ) (x : ℝ) :
    acoustic1SDSpatialOp c β u v w x =
      ![(c x : ℂ) ^ 2 * (deriv v x - w x), deriv u x - (β x : ℂ) * v x,
        (β x : ℂ) * (deriv v x - w x)] := rfl

/-- Componentwise evaluation of `acoustic1SDSpatialOp`. -/
@[simp, grind =]
theorem acoustic1SDSpatialOp_apply (c β : ℝ → ℝ) (u v w : ℝ → ℂ) (x : ℝ) (i : Fin 3) :
    acoustic1SDSpatialOp c β u v w x i =
      ![(c x : ℂ) ^ 2 * (deriv v x - w x), deriv u x - (β x : ℂ) * v x,
        (β x : ℂ) * (deriv v x - w x)] i := rfl

private theorem hasDerivAt_amp_mul_cexp (A : ℂ) (k x : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ A * Complex.exp (I * (k : ℂ) * (x' : ℂ)))
      (A * (I * (k : ℂ) * Complex.exp (I * (k : ℂ) * (x : ℂ)))) x := by
  have hx : HasDerivAt (fun x' : ℝ ↦ I * (k : ℂ) * (x' : ℂ)) (I * (k : ℂ)) x := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul (I * (k : ℂ))
  convert (hx.cexp).const_mul A using 1; ring

/-- Action of the continuum 1D 1SD spatial operator on a Fourier plane-wave mode
`(A, B, C)^T e^{i k x}` equals `(S(c(x), β(x), k) *ᵥ (A, B, C)) e^{i k x}`. -/
theorem acoustic1SDSpatialOp_planeWave (c β : ℝ → ℝ) (k : ℝ) (A B C : ℂ) (x : ℝ) :
    acoustic1SDSpatialOp c β
      (fun x' ↦ A * Complex.exp (I * (k : ℂ) * (x' : ℂ)))
      (fun x' ↦ B * Complex.exp (I * (k : ℂ) * (x' : ℂ)))
      (fun x' ↦ C * Complex.exp (I * (k : ℂ) * (x' : ℂ))) x =
      Complex.exp (I * (k : ℂ) * (x : ℂ)) •
        (continuumAcoustic1SDSymbol (c x) (β x) k *ᵥ ![A, B, C]) := by
  have hdu := (hasDerivAt_amp_mul_cexp A k x).deriv
  have hdv := (hasDerivAt_amp_mul_cexp B k x).deriv
  rw [acoustic1SDSpatialOp_def, hdu, hdv]
  ext i; fin_cases i <;> simp [continuumAcoustic1SDSymbol_def] <;> ring

end ContinuumSymbol

/-! ### Real and Imaginary Spectral Bounds -/

section SpectralBounds

/-- Theoretical upper bound `β_max = β₀ ((δ - Δx / 2) / δ)^2` on discrete PML damping. -/
def pmlBetaMax (β₀ δ dx : ℝ) : ℝ := β₀ * ((δ - dx / 2) / δ) ^ 2

/-- Definitional expansion of `pmlBetaMax`. -/
theorem pmlBetaMax_def (β₀ δ dx : ℝ) :
    pmlBetaMax β₀ δ dx = β₀ * ((δ - dx / 2) / δ) ^ 2 := rfl

/-- Bounds `0 ≤ pmlBetaMax β₀ δ dx ≤ β₀` when `0 ≤ β₀`, `0 < δ`, and `0 ≤ dx ≤ 2 * δ`. -/
theorem pmlBetaMax_nonneg_and_le {β₀ δ dx : ℝ} (hβ : 0 ≤ β₀) (hδ : 0 < δ)
    (hdx0 : 0 ≤ dx) (hdx : dx ≤ 2 * δ) :
    0 ≤ pmlBetaMax β₀ δ dx ∧ pmlBetaMax β₀ δ dx ≤ β₀ := by
  rw [pmlBetaMax_def]
  have h0 : 0 ≤ (δ - dx / 2) / δ := div_nonneg (by linarith) hδ.le
  have h1 : (δ - dx / 2) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith)
  exact ⟨by positivity, by nlinarith [show ((δ - dx / 2) / δ) ^ 2 ≤ 1 by nlinarith]⟩

/-- Positivity of `pmlBetaMax` for `0 < β₀`, `0 < δ`, and `dx < 2 * δ`. -/
theorem pmlBetaMax_pos {β₀ δ dx : ℝ} (hβ : 0 < β₀) (hδ : 0 < δ) (hdx : dx < 2 * δ) :
    0 < pmlBetaMax β₀ δ dx := by
  rw [pmlBetaMax_def]; exact mul_pos hβ (sq_pos_of_pos (div_pos (by linarith) hδ))

/-- At the half-cell offsets `a + Δx / 2` and `b - Δx / 2`, `pmlDamping1D` equals `pmlBetaMax`. -/
theorem pmlBetaMax_eq_pmlDamping1D_at_halfStep {a b δ β₀ dx : ℝ}
    (had : a + δ ≤ b - δ) (hdx0 : 0 < dx) (hdx : dx < 2 * δ) :
    pmlBetaMax β₀ δ dx = pmlDamping1D a b δ β₀ (a + dx / 2) ∧
      pmlBetaMax β₀ δ dx = pmlDamping1D a b δ β₀ (b - dx / 2) := by
  rw [pmlBetaMax_def]
  exact ⟨(pmlDamping1D_at_left_grid (by linarith) (by linarith)).symm,
    (pmlDamping1D_at_right_grid had (by linarith) (by linarith)).symm⟩

/-- On `[a + Δx / 2, b - Δx / 2]`, `pmlDamping1D` never exceeds `pmlBetaMax`. -/
theorem pmlDamping1D_le_pmlBetaMax {a b δ β₀ dx x : ℝ} (hβ : 0 ≤ β₀) (hδ : 0 < δ)
    (had : a + δ ≤ b - δ) (hdx : dx ≤ 2 * δ) (hx : x ∈ Set.Icc (a + dx / 2) (b - dx / 2)) :
    pmlDamping1D a b δ β₀ x ≤ pmlBetaMax β₀ δ dx := by
  rw [pmlBetaMax_def]; exact pmlDamping1D_le_sub_div hβ hδ had (by linarith) hx

/-- Closed axis-aligned rectangle `[xmin, xmax] × [-L, L]` in `ℂ`. -/
def closedRect (xmin xmax L : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Icc xmin xmax ∧ z.im ∈ Set.Icc (-L) L}

/-- Definitional expansion of `closedRect`. -/
theorem closedRect_def (xmin xmax L : ℝ) :
    closedRect xmin xmax L = {z : ℂ | z.re ∈ Set.Icc xmin xmax ∧ z.im ∈ Set.Icc (-L) L} := rfl

/-- Membership characterization for `closedRect`. -/
@[simp, grind =]
theorem mem_closedRect_iff {xmin xmax L : ℝ} {z : ℂ} :
    z ∈ closedRect xmin xmax L ↔ z.re ∈ Set.Icc xmin xmax ∧ z.im ∈ Set.Icc (-L) L := Iff.rfl

/-- Membership characterization for `closedRect` via `|z.im| ≤ L`. -/
theorem mem_closedRect_iff_abs_im {xmin xmax L : ℝ} {z : ℂ} :
    z ∈ closedRect xmin xmax L ↔ xmin ≤ z.re ∧ z.re ≤ xmax ∧ |z.im| ≤ L := by
  rw [mem_closedRect_iff, Set.mem_Icc, Set.mem_Icc, abs_le]; tauto

/-- Every `closedRect` is invariant under complex conjugation. -/
theorem star_mem_closedRect_iff {xmin xmax L : ℝ} {z : ℂ} :
    star z ∈ closedRect xmin xmax L ↔ z ∈ closedRect xmin xmax L := by
  simp only [mem_closedRect_iff, Complex.star_def, Complex.conj_re, Complex.conj_im, Set.mem_Icc]
  constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩

/-- Upper-half-plane containment of a real matrix spectrum in `closedRect` implies full
containment in `closedRect`. -/
theorem spectrum_subset_closedRect_of_nonneg_im {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} {xmin xmax L : ℝ}
    (h : spectrum ℂ (H.map Complex.ofReal) ∩ {z : ℂ | 0 ≤ z.im} ⊆ closedRect xmin xmax L) :
    spectrum ℂ (H.map Complex.ofReal) ⊆ closedRect xmin xmax L := by
  intro ζ hζ
  by_cases him : 0 ≤ ζ.im
  · exact h ⟨hζ, him⟩
  · push Not at him
    have hconj_im : 0 ≤ (star ζ).im := by simp only [Complex.star_def, Complex.conj_im]; linarith
    exact star_mem_closedRect_iff.mp (h ⟨mem_spectrum_conj_of_real hζ, hconj_im⟩)

/-- Spectral box bound for `continuumAcoustic1SDSymbol`: every eigenvalue lies in
`[-βMax, 0] × [-cMax / dx, cMax / dx]`. -/
theorem continuumAcoustic1SDSymbol_mem_box {c β k βMax cMax dx : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ βMax) (hc : |c| ≤ cMax) (hdx : 0 < dx) (hk : |k| ≤ 1 / dx)
    {ζ : ℂ} (hζ : ζ ∈ spectrum ℂ (continuumAcoustic1SDSymbol c β k)) :
    -βMax ≤ ζ.re ∧ ζ.re ≤ 0 ∧ |ζ.im| ≤ cMax / dx := by
  have hcMax : 0 ≤ cMax := le_trans (abs_nonneg c) hc
  have him : |c * k| ≤ cMax / dx := by
    rw [abs_mul]; calc |c| * |k| ≤ cMax * (1 / dx) := mul_le_mul hc hk (abs_nonneg k) hcMax
      _ = cMax / dx := by ring
  rw [mem_spectrum_continuumAcoustic1SDSymbol_iff] at hζ
  rcases hζ with rfl | rfl | rfl
  · exact ⟨by simp; linarith, by simp, by simp [div_nonneg hcMax hdx.le]⟩
  · simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.I_im, Complex.ofReal_im, sub_self, add_zero, Complex.add_im,
      Complex.neg_im, neg_zero, Complex.mul_im, mul_one, zero_add]
    exact ⟨by linarith, by linarith, him⟩
  · simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.I_im, Complex.ofReal_im, sub_self, sub_zero, Complex.sub_im,
      Complex.neg_im, neg_zero, Complex.mul_im, mul_one, add_zero, zero_sub, abs_neg]
    exact ⟨by linarith, by linarith, him⟩

/-- Set inclusion version of `continuumAcoustic1SDSymbol_mem_box` into `closedRect`. -/
theorem spectrum_continuumAcoustic1SDSymbol_subset_closedRect {c β k βMax cMax dx : ℝ}
    (hβ0 : 0 ≤ β) (hβ : β ≤ βMax) (hc : |c| ≤ cMax) (hdx : 0 < dx) (hk : |k| ≤ 1 / dx) :
    spectrum ℂ (continuumAcoustic1SDSymbol c β k) ⊆ closedRect (-βMax) 0 (cMax / dx) :=
  fun _ hζ ↦
    mem_closedRect_iff_abs_im.mpr (continuumAcoustic1SDSymbol_mem_box hβ0 hβ hc hdx hk hζ)

/-- Spectral box inclusion for `continuumAcoustic1SDSymbol` with `pmlDamping1D` on
`[a + Δx / 2, b - Δx / 2]`. -/
theorem spectrum_continuumAcoustic1SDSymbol_pmlDamping1D_subset_closedRect
    {a b δ β₀ dx x c cMax k : ℝ} (hβ0 : 0 ≤ β₀) (hδ : 0 < δ) (had : a + δ ≤ b - δ)
    (hdx0 : 0 < dx) (hdx : dx ≤ 2 * δ) (hx : x ∈ Set.Icc (a + dx / 2) (b - dx / 2))
    (hc : |c| ≤ cMax) (hk : |k| ≤ 1 / dx) :
    spectrum ℂ (continuumAcoustic1SDSymbol c (pmlDamping1D a b δ β₀ x) k) ⊆
      closedRect (-pmlBetaMax β₀ δ dx) 0 (cMax / dx) :=
  spectrum_continuumAcoustic1SDSymbol_subset_closedRect
    (pmlDamping1D_nonneg hβ0 x) (pmlDamping1D_le_pmlBetaMax hβ0 hδ had hdx hx) hc hdx0 hk

/-- Linear scaling of `cMax / dx`, PML-parameter independence of the imaginary eigenvalue part,
and zero-damping reduction `{0, ± i c k}`. -/
theorem continuumAcoustic1SDSymbol_scaling_and_zero_damping (α c cMax dx β k : ℝ) :
    ((α * cMax) / dx = α * (cMax / dx)) ∧
    ((-(β : ℂ) + ((c * k : ℝ) : ℂ) * I) ∈ spectrum ℂ (continuumAcoustic1SDSymbol c β k) ∧
      (-(β : ℂ) + ((c * k : ℝ) : ℂ) * I).im = c * k) ∧
    (spectrum ℂ (continuumAcoustic1SDSymbol c 0 k) =
      {0, ((c * k : ℝ) : ℂ) * I, -(((c * k : ℝ) : ℂ) * I)}) := by
  refine ⟨by ring, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_spectrum_continuumAcoustic1SDSymbol_iff]; exact Or.inr (Or.inl rfl)
  · simp [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re]
  · rw [spectrum_continuumAcoustic1SDSymbol]; simp [sub_eq_add_neg]

/-- Every eigenvalue of `continuumAcoustic1SDSymbol c β k` satisfies `ζ.re = 0 ∨ ζ.re = -β` and
`|ζ.im| ≤ |c| * |k|`. -/
theorem re_im_mem_spectrum_continuumAcoustic1SDSymbol (c β k : ℝ) {ζ : ℂ}
    (hζ : ζ ∈ spectrum ℂ (continuumAcoustic1SDSymbol c β k)) :
    (ζ.re = 0 ∨ ζ.re = -β) ∧ |ζ.im| ≤ |c| * |k| := by
  rw [mem_spectrum_continuumAcoustic1SDSymbol_iff] at hζ
  rcases hζ with rfl | rfl | rfl
  · exact ⟨Or.inl rfl, by simp [mul_nonneg (abs_nonneg c) (abs_nonneg k)]⟩
  · refine ⟨Or.inr ?_, ?_⟩ <;>
      simp [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.neg_im, Complex.mul_im, abs_mul]
  · refine ⟨Or.inr ?_, ?_⟩ <;>
      simp [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, abs_neg,
        abs_mul]

end SpectralBounds

/-! ### Rectangle-to-Ellipse Enclosure and Capacity Optimality -/

section EllipseEnclosure

/-- A closed rectangle `[xmin, xmax] × [-L, L]` is enclosed in
`closedFaberEllipse ((xmin + xmax) / 2) a b` when `0 < a`, `0 < b`, and
`(w / a)^2 + (L / b)^2 ≤ 1`. -/
theorem closedRect_subset_closedFaberEllipse {xmin xmax L a b : ℝ}
    (hxm : xmin ≤ xmax) (hL : 0 ≤ L) (ha : 0 < a) (hb : 0 < b)
    (h : (((xmax - xmin) / 2) / a) ^ 2 + (L / b) ^ 2 ≤ 1) :
    closedRect xmin xmax L ⊆ Complex.closedFaberEllipse (((xmin + xmax) / 2 : ℝ) : ℂ) a b := by
  intro z hz
  rw [mem_closedRect_iff_abs_im] at hz; rw [Complex.mem_closedFaberEllipse_iff]
  have hw : 0 ≤ (xmax - xmin) / 2 := by linarith
  have hre : |(z - (((xmin + xmax) / 2 : ℝ) : ℂ)).re| ≤ (xmax - xmin) / 2 := by
    rw [Complex.sub_re, Complex.ofReal_re, abs_le]; constructor <;> linarith [hz.1, hz.2.1]
  have him : |(z - (((xmin + xmax) / 2 : ℝ) : ℂ)).im| ≤ L := by
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hz.2.2
  have hre_sq : ((z - (((xmin + xmax) / 2 : ℝ) : ℂ)).re / a) ^ 2 ≤
      (((xmax - xmin) / 2) / a) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_div, abs_div, abs_of_pos ha, abs_of_nonneg hw]
    exact div_le_div_of_nonneg_right hre ha.le
  have him_sq : ((z - (((xmin + xmax) / 2 : ℝ) : ℂ)).im / b) ^ 2 ≤ (L / b) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_div, abs_div, abs_of_pos hb, abs_of_nonneg hL]
    exact div_le_div_of_nonneg_right him hb.le
  linarith

/-- The top-right corner `xmax + i L` belongs to `closedRect xmin xmax L`. -/
theorem corner_mem_closedRect {xmin xmax L : ℝ} (hxm : xmin ≤ xmax) (hL : 0 ≤ L) :
    (xmax : ℂ) + (L : ℂ) * I ∈ closedRect xmin xmax L := by
  rw [mem_closedRect_iff_abs_im]; exact ⟨by simp [hxm], by simp, by simp [abs_of_nonneg hL]⟩

/-- Corner membership `xmax + i L ∈ closedFaberEllipse ((xmin + xmax) / 2) a b` iff
`(w / a)^2 + (L / b)^2 ≤ 1`. -/
theorem corner_mem_closedFaberEllipse_iff {xmin xmax L a b : ℝ} :
    (xmax : ℂ) + (L : ℂ) * I ∈
        Complex.closedFaberEllipse (((xmin + xmax) / 2 : ℝ) : ℂ) a b ↔
      (((xmax - xmin) / 2) / a) ^ 2 + (L / b) ^ 2 ≤ 1 := by
  rw [Complex.mem_closedFaberEllipse_iff]
  have hre : ((xmax : ℂ) + (L : ℂ) * I - (((xmin + xmax) / 2 : ℝ) : ℂ)).re =
      (xmax - xmin) / 2 := by
    simp [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]; ring
  have him : ((xmax : ℂ) + (L : ℂ) * I - (((xmin + xmax) / 2 : ℝ) : ℂ)).im = L := by
    simp [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re]
  rw [hre, him]

/-- Necessary and sufficient condition for enclosing `closedRect xmin xmax L` in
`closedFaberEllipse ((xmin + xmax) / 2) a b` (`0 < a, 0 < b`). -/
theorem closedRect_subset_closedFaberEllipse_iff {xmin xmax L a b : ℝ}
    (hxm : xmin ≤ xmax) (hL : 0 ≤ L) (ha : 0 < a) (hb : 0 < b) :
    closedRect xmin xmax L ⊆ Complex.closedFaberEllipse (((xmin + xmax) / 2 : ℝ) : ℂ) a b ↔
      (((xmax - xmin) / 2) / a) ^ 2 + (L / b) ^ 2 ≤ 1 :=
  ⟨fun hsub ↦ corner_mem_closedFaberEllipse_iff.mp (hsub (corner_mem_closedRect hxm hL)),
   closedRect_subset_closedFaberEllipse hxm hL ha hb⟩

/-- Horizontal semi-axis `√2 · w` of the `√2`-scaled enclosing ellipse. -/
def sqrt2EllipseA (w : ℝ) : ℝ := Real.sqrt 2 * w

/-- Vertical semi-axis `√2 · L` of the `√2`-scaled enclosing ellipse. -/
def sqrt2EllipseB (L : ℝ) : ℝ := Real.sqrt 2 * L

/-- Definitional expansion of `sqrt2EllipseA`. -/
theorem sqrt2EllipseA_def (w : ℝ) : sqrt2EllipseA w = Real.sqrt 2 * w := rfl

/-- Definitional expansion of `sqrt2EllipseB`. -/
theorem sqrt2EllipseB_def (L : ℝ) : sqrt2EllipseB L = Real.sqrt 2 * L := rfl

/-- The `√2`-scaled semi-axes enclose `closedRect xmin xmax L` when `xmin < xmax` and `0 < L`. -/
theorem closedRect_subset_sqrt2FaberEllipse {xmin xmax L : ℝ} (hxm : xmin < xmax) (hL : 0 < L) :
    closedRect xmin xmax L ⊆
      Complex.closedFaberEllipse (((xmin + xmax) / 2 : ℝ) : ℂ)
        (sqrt2EllipseA ((xmax - xmin) / 2)) (sqrt2EllipseB L) := by
  have hw : 0 < (xmax - xmin) / 2 := by linarith
  have hs0 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcancel : ∀ t : ℝ, t ≠ 0 → (t / (Real.sqrt 2 * t)) ^ 2 = 1 / 2 := fun t ht ↦ by
    field_simp [ht, hs0.ne']; rw [Real.sq_sqrt (by norm_num)]
  have heq : (((xmax - xmin) / 2) / sqrt2EllipseA ((xmax - xmin) / 2)) ^ 2 +
      (L / sqrt2EllipseB L) ^ 2 = 1 := by
    rw [sqrt2EllipseA_def, sqrt2EllipseB_def, hcancel _ hw.ne', hcancel _ hL.ne']; norm_num
  exact closedRect_subset_closedFaberEllipse hxm.le hL.le (mul_pos hs0 hw) (mul_pos hs0 hL) heq.le

/-- Horizontal semi-axis `w^(2/3) √(w^(2/3) + L^(2/3))` of the capacity-optimal ellipse. -/
def optimalEllipseA (w L : ℝ) : ℝ :=
  w ^ (2 / 3 : ℝ) * Real.sqrt (w ^ (2 / 3 : ℝ) + L ^ (2 / 3 : ℝ))

/-- Vertical semi-axis `L^(2/3) √(w^(2/3) + L^(2/3))` of the capacity-optimal ellipse. -/
def optimalEllipseB (w L : ℝ) : ℝ :=
  L ^ (2 / 3 : ℝ) * Real.sqrt (w ^ (2 / 3 : ℝ) + L ^ (2 / 3 : ℝ))

/-- Definitional expansion of `optimalEllipseA`. -/
theorem optimalEllipseA_def (w L : ℝ) :
    optimalEllipseA w L =
      w ^ (2 / 3 : ℝ) * Real.sqrt (w ^ (2 / 3 : ℝ) + L ^ (2 / 3 : ℝ)) := rfl

/-- Definitional expansion of `optimalEllipseB`. -/
theorem optimalEllipseB_def (w L : ℝ) :
    optimalEllipseB w L =
      L ^ (2 / 3 : ℝ) * Real.sqrt (w ^ (2 / 3 : ℝ) + L ^ (2 / 3 : ℝ)) := rfl

/-- Positivity of `optimalEllipseA` and `optimalEllipseB` for `0 < w, L`. -/
theorem optimalEllipse_pos {w L : ℝ} (hw : 0 < w) (hL : 0 < L) :
    0 < optimalEllipseA w L ∧ 0 < optimalEllipseB w L := by
  have hS : 0 < w ^ (2 / 3 : ℝ) + L ^ (2 / 3 : ℝ) :=
    add_pos (Real.rpow_pos_of_pos hw _) (Real.rpow_pos_of_pos hL _)
  rw [optimalEllipseA_def, optimalEllipseB_def]
  exact ⟨mul_pos (Real.rpow_pos_of_pos hw _) (Real.sqrt_pos.mpr hS),
    mul_pos (Real.rpow_pos_of_pos hL _) (Real.sqrt_pos.mpr hS)⟩

private theorem rpow_third_pow_three {x : ℝ} (hx : 0 < x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

private theorem rpow_third_pow_two {x : ℝ} (hx : 0 < x) :
    (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

/-- The capacity-optimal semi-axes satisfy `(w / a₀)^2 + (L / b₀)^2 = 1`. -/
theorem optimalEllipse_eq_one {w L : ℝ} (hw : 0 < w) (hL : 0 < L) :
    (w / optimalEllipseA w L) ^ 2 + (L / optimalEllipseB w L) ^ 2 = 1 := by
  rw [optimalEllipseA_def, optimalEllipseB_def]
  set S : ℝ := w ^ (2 / 3 : ℝ) + L ^ (2 / 3 : ℝ)
  have hS : 0 < S := add_pos (Real.rpow_pos_of_pos hw _) (Real.rpow_pos_of_pos hL _)
  have hratio : ∀ t : ℝ, 0 < t →
      (t / (t ^ (2 / 3 : ℝ) * Real.sqrt S)) ^ 2 = t ^ (2 / 3 : ℝ) / S := fun t ht ↦ by
    have htfac : t ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ) = t := by rw [← Real.rpow_add ht]; norm_num
    have htd : t / (t ^ (2 / 3 : ℝ) * Real.sqrt S) = t ^ (1 / 3 : ℝ) / Real.sqrt S := by
      calc t / (t ^ (2 / 3 : ℝ) * Real.sqrt S)
        _ = (t ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ)) / (Real.sqrt S * t ^ (2 / 3 : ℝ)) := by
            rw [htfac, mul_comm (Real.sqrt S)]
        _ = t ^ (1 / 3 : ℝ) / Real.sqrt S :=
            mul_div_mul_right _ _ (Real.rpow_pos_of_pos ht _).ne'
    rw [htd, div_pow, rpow_third_pow_two ht, Real.sq_sqrt hS.le]
  rw [hratio w hw, hratio L hL, ← add_div]; exact div_self hS.ne'

/-- Sum of semi-axes of the capacity-optimal ellipse equals `(w^(2/3) + L^(2/3))^(3/2)`. -/
theorem optimalEllipseA_add_optimalEllipseB {w L : ℝ} (hw : 0 ≤ w) (hL : 0 ≤ L) :
    optimalEllipseA w L + optimalEllipseB w L =
      (w ^ (2 / 3 : ℝ) + L ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
  rw [optimalEllipseA_def, optimalEllipseB_def]
  set S : ℝ := w ^ (2 / 3 : ℝ) + L ^ (2 / 3 : ℝ)
  have hS : 0 ≤ S := add_nonneg (Real.rpow_nonneg hw _) (Real.rpow_nonneg hL _)
  calc w ^ (2 / 3 : ℝ) * Real.sqrt S + L ^ (2 / 3 : ℝ) * Real.sqrt S = S * Real.sqrt S := by ring
    _ = S ^ (1 : ℝ) * S ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = S ^ (3 / 2 : ℝ) := by
      rcases eq_or_lt_of_le hS with hS0 | hSpos
      · rw [← hS0]; norm_num
      · rw [← Real.rpow_add hSpos]; norm_num

/-- Faber logarithmic capacity of the optimal ellipse equals `(w^(2/3) + L^(2/3))^(3/2) / 2`. -/
theorem faberCapacity_optimalEllipse {w L : ℝ} (hw : 0 ≤ w) (hL : 0 ≤ L) :
    Complex.faberCapacity (optimalEllipseA w L) (optimalEllipseB w L) =
      (w ^ (2 / 3 : ℝ) + L ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) / 2 := by
  rw [Complex.faberCapacity_def, optimalEllipseA_add_optimalEllipseB hw hL]

/-- The capacity-optimal ellipse encloses `closedRect xmin xmax L` (`xmin < xmax, 0 < L`). -/
theorem closedRect_subset_optimalFaberEllipse {xmin xmax L : ℝ} (hxm : xmin < xmax) (hL : 0 < L) :
    closedRect xmin xmax L ⊆
      Complex.closedFaberEllipse (((xmin + xmax) / 2 : ℝ) : ℂ)
        (optimalEllipseA ((xmax - xmin) / 2) L) (optimalEllipseB ((xmax - xmin) / 2) L) := by
  have hw : 0 < (xmax - xmin) / 2 := by linarith
  have hp := optimalEllipse_pos hw hL
  exact closedRect_subset_closedFaberEllipse hxm.le hL.le hp.1 hp.2
    (optimalEllipse_eq_one hw hL).le

/-- Elementary cubic Young inequality `3 x^2 y ≤ 2 x^3 + y^3` for `0 ≤ x, y`. -/
theorem three_mul_sq_mul_le_two_mul_cube_add_cube {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3 * x ^ 2 * y ≤ 2 * x ^ 3 + y ^ 3 := by
  have hid : (x - y) ^ 2 * (2 * x + y) = 2 * x ^ 3 + y ^ 3 - 3 * x ^ 2 * y := by ring
  linarith [mul_nonneg (sq_nonneg (x - y)) (by linarith : 0 ≤ 2 * x + y)]

/-- Polynomial form of capacity optimality (`w = u^3`, `L = v^3`, `a = α^3`, `b = β^3`):
if `(u^3 / α^3)^2 + (v^3 / β^3)^2 ≤ 1`, then `(u^2 + v^2)^(3/2) ≤ α^3 + β^3`. -/
theorem optimal_ellipse_sum_le_of_cubed {u v α β : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hα : 0 < α) (hβ : 0 < β) (h : (u ^ 3 / α ^ 3) ^ 2 + (v ^ 3 / β ^ 3) ^ 2 ≤ 1) :
    Real.sqrt (u ^ 2 + v ^ 2) ^ 3 ≤ α ^ 3 + β ^ 3 := by
  set s : ℝ := Real.sqrt (u ^ 2 + v ^ 2)
  have hS : 0 < u ^ 2 + v ^ 2 := by positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hS
  have hs2 : s ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hS.le
  have hstep : ∀ p q : ℝ, 0 < q →
      3 * p ^ 2 / s ^ 2 ≤ 2 * q ^ 3 / s ^ 3 + (p ^ 3 / q ^ 3) ^ 2 := fun p q hq ↦ by
    have hy := three_mul_sq_mul_le_two_mul_cube_add_cube
      (div_nonneg hq.le hs.le) (sq_nonneg (p / q))
    have hl : 3 * (q / s) ^ 2 * (p / q) ^ 2 = 3 * p ^ 2 / s ^ 2 := by field_simp [hq.ne', hs.ne']
    have hr : 2 * (q / s) ^ 3 + ((p / q) ^ 2) ^ 3 =
        2 * q ^ 3 / s ^ 3 + (p ^ 3 / q ^ 3) ^ 2 := by ring
    rwa [hl, hr] at hy
  have hsum : 3 * (u ^ 2 + v ^ 2) / s ^ 2 ≤
      2 * ((α ^ 3 + β ^ 3) / s ^ 3) + ((u ^ 3 / α ^ 3) ^ 2 + (v ^ 3 / β ^ 3) ^ 2) := by
    calc 3 * (u ^ 2 + v ^ 2) / s ^ 2 = 3 * u ^ 2 / s ^ 2 + 3 * v ^ 2 / s ^ 2 := by ring
      _ ≤ (2 * α ^ 3 / s ^ 3 + (u ^ 3 / α ^ 3) ^ 2) +
            (2 * β ^ 3 / s ^ 3 + (v ^ 3 / β ^ 3) ^ 2) :=
          add_le_add (hstep u α hα) (hstep v β hβ)
      _ = 2 * ((α ^ 3 + β ^ 3) / s ^ 3) + ((u ^ 3 / α ^ 3) ^ 2 + (v ^ 3 / β ^ 3) ^ 2) := by ring
  rw [show 3 * (u ^ 2 + v ^ 2) / s ^ 2 = 3 by rw [hs2]; field_simp [hs.ne']] at hsum
  exact (one_le_div (pow_pos hs 3)).mp (by linarith)

/-- Among all enclosing ellipses `(w / a)^2 + (L / b)^2 ≤ 1` (`a, b > 0`), the semi-axis sum
`a + b` is minimized by `(w^(2/3) + L^(2/3))^(3/2)`. -/
theorem optimalEllipse_minimal_sum {w L a b : ℝ} (hw : 0 < w) (hL : 0 < L)
    (ha : 0 < a) (hb : 0 < b) (h : (w / a) ^ 2 + (L / b) ^ 2 ≤ 1) :
    (w ^ (2 / 3 : ℝ) + L ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤ a + b := by
  have hcub := optimal_ellipse_sum_le_of_cubed
    (Real.rpow_pos_of_pos hw _) (Real.rpow_pos_of_pos hL _)
    (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
    (by rwa [rpow_third_pow_three hw, rpow_third_pow_three hL,
      rpow_third_pow_three ha, rpow_third_pow_three hb])
  rw [rpow_third_pow_three ha, rpow_third_pow_three hb,
    rpow_third_pow_two hw, rpow_third_pow_two hL] at hcub
  set S : ℝ := w ^ (2 / 3 : ℝ) + L ^ (2 / 3 : ℝ)
  have hS : 0 < S := add_pos (Real.rpow_pos_of_pos hw _) (Real.rpow_pos_of_pos hL _)
  rwa [show S ^ (3 / 2 : ℝ) = Real.sqrt S ^ 3 by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hS.le]; norm_num]

/-- Capacity optimality: `optimalEllipseA w L`, `optimalEllipseB w L` achieves the minimal
Faber logarithmic capacity among all ellipses satisfying `(w / a)^2 + (L / b)^2 ≤ 1`. -/
theorem faberCapacity_optimalEllipse_le {w L a b : ℝ} (hw : 0 < w) (hL : 0 < L)
    (ha : 0 < a) (hb : 0 < b) (h : (w / a) ^ 2 + (L / b) ^ 2 ≤ 1) :
    Complex.faberCapacity (optimalEllipseA w L) (optimalEllipseB w L) ≤
      Complex.faberCapacity a b := by
  rw [faberCapacity_optimalEllipse hw.le hL.le, Complex.faberCapacity_def]
  exact div_le_div_of_nonneg_right (optimalEllipse_minimal_sum hw hL ha hb h) (by norm_num)

/-- Capacity optimality phrased via rectangle enclosure: any centered ellipse enclosing
`closedRect xmin xmax L` has Faber capacity at least that of the optimal ellipse. -/
theorem faberCapacity_optimalEllipse_le_of_subset {xmin xmax L a b : ℝ}
    (hxm : xmin < xmax) (hL : 0 < L) (ha : 0 < a) (hb : 0 < b)
    (hsub : closedRect xmin xmax L ⊆
      Complex.closedFaberEllipse (((xmin + xmax) / 2 : ℝ) : ℂ) a b) :
    Complex.faberCapacity (optimalEllipseA ((xmax - xmin) / 2) L)
        (optimalEllipseB ((xmax - xmin) / 2) L) ≤ Complex.faberCapacity a b :=
  faberCapacity_optimalEllipse_le (by linarith) hL ha hb
    ((closedRect_subset_closedFaberEllipse_iff hxm.le hL.le ha hb).mp hsub)

/-- End-to-end enclosure for a real matrix `H` whose upper-half-plane spectrum lies in
`closedRect (-βMax) 0 L`: the full spectrum lies in the optimal enclosing Faber ellipse. -/
theorem spectrum_subset_optimalFaberEllipse_of_nonneg_im {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} {βMax L : ℝ} (hβ : 0 < βMax) (hL : 0 < L)
    (h : spectrum ℂ (H.map Complex.ofReal) ∩ {z : ℂ | 0 ≤ z.im} ⊆ closedRect (-βMax) 0 L) :
    spectrum ℂ (H.map Complex.ofReal) ⊆
      Complex.closedFaberEllipse ((-βMax / 2 : ℝ) : ℂ)
        (optimalEllipseA (βMax / 2) L) (optimalEllipseB (βMax / 2) L) := by
  have hopt := closedRect_subset_optimalFaberEllipse (by linarith : -βMax < 0) hL
  rw [show (-βMax + 0) / 2 = -βMax / 2 by ring,
    show (0 - -βMax) / 2 = βMax / 2 by ring] at hopt
  exact (spectrum_subset_closedRect_of_nonneg_im h).trans hopt

/-- End-to-end enclosure of the continuum 1D 1SD symbol spectrum in the optimal ellipse. -/
theorem spectrum_continuumAcoustic1SDSymbol_pmlDamping1D_subset_optimalFaberEllipse
    {a b δ β₀ dx x c cMax k : ℝ} (hβ : 0 < β₀) (hδ : 0 < δ) (had : a + δ ≤ b - δ)
    (hdx0 : 0 < dx) (hdx : dx < 2 * δ) (hx : x ∈ Set.Icc (a + dx / 2) (b - dx / 2))
    (hc : |c| ≤ cMax) (hcMax : 0 < cMax) (hk : |k| ≤ 1 / dx) :
    spectrum ℂ (continuumAcoustic1SDSymbol c (pmlDamping1D a b δ β₀ x) k) ⊆
      Complex.closedFaberEllipse ((-pmlBetaMax β₀ δ dx / 2 : ℝ) : ℂ)
        (optimalEllipseA (pmlBetaMax β₀ δ dx / 2) (cMax / dx))
        (optimalEllipseB (pmlBetaMax β₀ δ dx / 2) (cMax / dx)) := by
  have hbox := spectrum_continuumAcoustic1SDSymbol_pmlDamping1D_subset_closedRect
    hβ.le hδ had hdx0 hdx.le hx hc hk
  have hbpos : 0 < pmlBetaMax β₀ δ dx := pmlBetaMax_pos hβ hδ hdx
  have hopt := closedRect_subset_optimalFaberEllipse
    (by linarith : -pmlBetaMax β₀ δ dx < 0) (div_pos hcMax hdx0)
  rw [show (-pmlBetaMax β₀ δ dx + 0) / 2 = -pmlBetaMax β₀ δ dx / 2 by ring,
    show (0 - -pmlBetaMax β₀ δ dx) / 2 = pmlBetaMax β₀ δ dx / 2 by ring] at hopt
  exact hbox.trans hopt

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Positive witness: `closedRect (-30) 0 100` is enclosed in the `√2`-scaled, optimal, and
Pythagorean `(25, 125)` Faber ellipses centered at `-15`. -/
theorem closedRect_neg30_0_100_enclosure_witnesses :
    (closedRect (-30) 0 100 ⊆
      Complex.closedFaberEllipse (-15 : ℂ) (sqrt2EllipseA 15) (sqrt2EllipseB 100)) ∧
    (closedRect (-30) 0 100 ⊆
      Complex.closedFaberEllipse (-15 : ℂ) (optimalEllipseA 15 100) (optimalEllipseB 15 100)) ∧
    (closedRect (-30) 0 100 ⊆ Complex.closedFaberEllipse (-15 : ℂ) 25 125) := by
  have h1 : ((((-30 + 0) / 2 : ℝ) : ℂ)) = (-15 : ℂ) := by push_cast; norm_num
  have h2 : (0 - -30) / 2 = (15 : ℝ) := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h := closedRect_subset_sqrt2FaberEllipse (xmin := -30) (xmax := 0) (L := 100)
      (by norm_num) (by norm_num); rwa [h1, h2] at h
  · have h := closedRect_subset_optimalFaberEllipse (xmin := -30) (xmax := 0) (L := 100)
      (by norm_num) (by norm_num); rwa [h1, h2] at h
  · have h := closedRect_subset_closedFaberEllipse (xmin := -30) (xmax := 0) (L := 100)
      (a := 25) (b := 125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [h1] at h

/-- Negative witness: if `(w / a)^2 + (L / b)^2 > 1`, `xmax + i L` lies in `closedRect`
but outside `closedFaberEllipse ((xmin + xmax) / 2) a b`. -/
theorem corner_not_mem_closedFaberEllipse_of_gt_one {xmin xmax L a b : ℝ}
    (hxm : xmin ≤ xmax) (hL : 0 ≤ L) (hgt : 1 < (((xmax - xmin) / 2) / a) ^ 2 + (L / b) ^ 2) :
    (xmax : ℂ) + (L : ℂ) * I ∈ closedRect xmin xmax L ∧
      (xmax : ℂ) + (L : ℂ) * I ∉ Complex.closedFaberEllipse (((xmin + xmax) / 2 : ℝ) : ℂ) a b :=
  ⟨corner_mem_closedRect hxm hL,
   fun hm ↦ not_le.mpr hgt (corner_mem_closedFaberEllipse_iff.mp hm)⟩

/-- Concrete negative witness (`100 i ∉ closedFaberEllipse (-15) 15 100`) and spectrum witness
for `continuumAcoustic1SDSymbol 3 10 5`. -/
theorem neg_and_spectrum_witnesses :
    ((100 : ℂ) * I ∈ closedRect (-30) 0 100 ∧
      (100 : ℂ) * I ∉ Complex.closedFaberEllipse (-15 : ℂ) 15 100) ∧
    (spectrum ℂ (continuumAcoustic1SDSymbol 3 10 5) =
      {0, -10 + 15 * I, -10 - 15 * I} ∧
    spectrum ℂ (continuumAcoustic1SDSymbol 3 10 5) ⊆ closedRect (-10) 0 15 ∧
    spectrum ℂ (continuumAcoustic1SDSymbol 3 10 5) ⊆
      Complex.closedFaberEllipse (-5 : ℂ) (optimalEllipseA 5 15) (optimalEllipseB 5 15)) := by
  have hneg := corner_not_mem_closedFaberEllipse_of_gt_one (xmin := -30) (xmax := 0) (L := 100)
    (a := 15) (b := 100) (by norm_num) (by norm_num) (by norm_num)
  simp only [Complex.ofReal_zero, zero_add] at hneg
  rw [show ((((-30 + 0) / 2 : ℝ) : ℂ)) = (-15 : ℂ) by push_cast; norm_num] at hneg
  have hspec : spectrum ℂ (continuumAcoustic1SDSymbol 3 10 5) =
      {0, -10 + 15 * I, -10 - 15 * I} := by rw [spectrum_continuumAcoustic1SDSymbol]; norm_num
  have hbox : spectrum ℂ (continuumAcoustic1SDSymbol 3 10 5) ⊆ closedRect (-10) 0 15 := by
    have h := spectrum_continuumAcoustic1SDSymbol_subset_closedRect
      (c := 3) (β := 10) (k := 5) (βMax := 10) (cMax := 3) (dx := 1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [show (3 / (1 / 5) : ℝ) = 15 by norm_num] at h
  have hopt := closedRect_subset_optimalFaberEllipse (xmin := -10) (xmax := 0) (L := 15)
    (by norm_num) (by norm_num)
  rw [show ((((-10 + 0) / 2 : ℝ) : ℂ)) = (-5 : ℂ) by push_cast; norm_num,
    show (0 - -10) / 2 = (5 : ℝ) by norm_num] at hopt
  exact ⟨hneg, hspec, hbox, hbox.trans hopt⟩

end EllipseEnclosure

end Papers.arxiv_2211_00084
