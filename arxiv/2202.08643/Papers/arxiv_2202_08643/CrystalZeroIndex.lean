module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Crystal Optics Dispersion Surfaces, Complex Eigenvectors, and Uniform Zero-Index Limit

Formalization of Section VII.1 (, crystal optics dispersion surfaces,
isotropic/uniaxial/complex eigenvector regimes, Cauchy-Riemann reduction, and interface modes)
of S. A. R. Horsley, *Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`),
under standard Lean axioms.

## Main declarations

* Crystal optics (`eq:vector_helmholtz_1`, `eq:dispersion_surface`, `eq:permittivity_inverse`,
  `eq:index_function`): `rankOneOuter2`, `rankOneOuter2Conj`, `rankOneOuter2Conj_eq_transpose`,
  `orthonormal2_completeness`, `orthonormal2_conj_completeness`,
  `orthonormal2_parseval_inPlaneCrossEz`, `vectorHelmholtz_planeWave_eq`,
  `dispersion_surface_of_vectorHelmholtz`, `permittivity_spectral_decomp`,
  `permittivityInv_spectral_decomp`, `rankOneOuter2Conj_ePlus2_mulVec_self`,
  `rankOneOuter2Conj_eigenvalue_swap_counterexample`, `anisotropicRefractiveIndex_pos`,
  `anisotropicRefractiveIndex_inv_sq_eq`, `anisotropicRefractiveIndex_isotropic`.
* Uniaxial and hyperbolic crystals: `uniaxial_anisotropicRefractiveIndex_eq`,
  `uniaxial_anisotropicRefractiveIndex_zero`, `uniaxial_anisotropicRefractiveIndex_pi_div_two`,
  `uniaxial_anisotropicRefractiveIndex_bounds`, `hyperbolic_anisotropicIndexInvSq_axis_signs`,
  `uniaxial_zero_index_erratum`, `fig17b_uniaxial_values`.
* Complex eigenvectors, `eq:dispersion_k`, and interface modes:
  `im_mul_conj_ne_zero_iff_not_real_collinear`, `complex_eigenvector_normSq_lower_bound`,
  `complex_eigenvector_uniform_zero_index_bound`, `complex_eigenvector_zero_index_uniform`,
  `ePlus2_eMinus2_orthonormal`, `ePlus2_anisotropicRefractiveIndex_eq`, `ePlus2_zero_index_limit`,
  `captionComplexE1`, `captionComplexE2Orig`, `captionComplexE2Orth`,
  `captionComplex_orig_nonorthogonal`, `captionComplex_orth_orthonormal`,
  `captionComplex_zero_index_limit`, `inPlaneKCovCrossEz`, `dispersion_k_quadratic_eq`,
  `anisotropicIndexInvSq_mul_sq_eq`, `dispersion_k_polar_iff_surface`,
  `dispersion_k_zero_index_bound`, `dispersion_k_zero_index_tendsto`,
  `real_eZ3_cross_dot_eq_hermitianInner`, `eZ3_cross_ePlus3_dot_grad_eq_zero_iff`,
  `eZ3_cross_eMinus3_dot_grad_eq_zero_iff`,
  `hermitianInner_eZ3_cross_ePlus3_dot_grad_eq_zero_iff`, `holoInterfaceMode`,
  `antiHoloInterfaceMode`, `holoInterfaceMode_wirtingerDbar`, `holoInterfaceMode_decay`,
  `antiHoloInterfaceMode_wirtingerDz_and_dbar_erratum`, `eZ3_cross_ePlus3_dot_vs_conj_mismatch`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VII.1 (lines 857-913): , ,
, , , and
Figure 17.

## Formalization Notes

* In Section VII.1 (lines 894-895), the two branch labels for the uniaxial limit
  $\epsilon_1 \to 0^+$ with fixed $\epsilon_2 > 0$ are swapped: propagation along $x$ ($\theta = 0$)
  gives $n(0) = \sqrt{\epsilon_2} \neq 0$, whereas propagation along $y$ ($\theta = \pi/2$) gives
  $n(\pi/2) = \sqrt{\epsilon_1} \to 0$, matching Figure 17(b) (`uniaxial_zero_index_erratum`).
* In line 889, the completeness sum reverses the outer-product factors to
  $e_1^\star \otimes e_1 + e_2^\star \otimes e_2$ (`rankOneOuter2Conj`), which preserves $I_2$
  (`orthonormal2_conj_completeness`) but annihilates $e_+$ (`rankOneOuter2Conj_ePlus2_mulVec_self`)
  and exchanges the eigenvalues $\varepsilon_1^{-1}$ and $\varepsilon_2^{-1}$
  (`rankOneOuter2Conj_eigenvalue_swap_counterexample`).
* In lines 908-911, $e_1 \cdot (k \times e_z)$ and $\langle e_z \times e_1 \mid \nabla h \rangle$
  agree for real eigenvectors (`real_eZ3_cross_dot_eq_hermitianInner`), whereas for $e_1 = e_+$
  they select `holoInterfaceMode` vs. `antiHoloInterfaceMode`
  (`eZ3_cross_ePlus3_dot_vs_conj_mismatch`).
* In lines 834 and 912, $\partial_x h + i \partial_y h = 0$ (`wirtingerDbar`) is solved by the
  holomorphic mode $\exp(i k (x + i y))$ (`holoInterfaceMode`), whereas the anti-holomorphic mode
  $\exp(-i k (x - i y))$ (`antiHoloInterfaceMode`) solves $\partial_x h - i \partial_y h = 0$
  (`wirtingerDz`) and has $\partial_x h + i \partial_y h = -2 i k h \neq 0$ for $k \neq 0$
  (`antiHoloInterfaceMode_wirtingerDz_and_dbar_erratum`).
* In the caption of Figure 17(d) (line 866), $(2, i)/\sqrt{5}$ and $(1, 2i)/\sqrt{5}$ have
  Hermitian inner product $4/5 \neq 0$ (`captionComplex_orig_nonorthogonal`); the Hermitian
  orthonormal partner is $(1, -2i)/\sqrt{5}$ (`captionComplex_orth_orthonormal`).
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Electromagnetism Filter Matrix
open scoped Matrix Topology

/-! ### Crystal Optics: Spectral Decomposition and Dispersion Surface -/

/-- Rank-one Hermitian outer product $|e\rangle\langle e| = e \otimes e^\star$ on $\mathbb{C}^2$. -/
def rankOneOuter2 (e : Vec2C) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ e i * starRingEnd ℂ (e j)

lemma rankOneOuter2_def (e : Vec2C) :
    rankOneOuter2 e = Matrix.of fun i j ↦ e i * starRingEnd ℂ (e j) := by rfl

@[simp, grind =]
lemma rankOneOuter2_apply (e : Vec2C) (i j : Fin 2) :
    rankOneOuter2 e i j = e i * starRingEnd ℂ (e j) := by rfl

/-- Symmetry of the rank-one outer product: $(e \otimes e^\star)^\dagger = e \otimes e^\star$. -/
theorem rankOneOuter2_isHermitian (e : Vec2C) : (rankOneOuter2 e).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  simp [rankOneOuter2_apply, mul_comm]

/-- Action of `rankOneOuter2 e` on a vector $w \in \mathbb{C}^2$:
$(e \otimes e^\star) w = \langle e \mid w \rangle e$. -/
theorem rankOneOuter2_mulVec (e w : Vec2C) :
    rankOneOuter2 e *ᵥ w = hermitianInner e w • e := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rankOneOuter2_apply, Pi.smul_apply,
    smul_eq_mul, hermitianInner_apply]
  ring

/-- Completeness relation $e_1 \otimes e_1^\star + e_2 \otimes e_2^\star = I_2$ for any
orthonormal basis $\{e_1, e_2\} \subset \mathbb{C}^2$. -/
theorem orthonormal2_completeness {e₁ e₂ : Vec2C} (h11 : hermitianInner e₁ e₁ = 1)
    (h22 : hermitianInner e₂ e₂ = 1) (h12 : hermitianInner e₁ e₂ = 0) :
    rankOneOuter2 e₁ + rankOneOuter2 e₂ = 1 := by
  have h21 : hermitianInner e₂ e₁ = 0 := by
    rw [← hermitianInner_conj_symm, h12, map_zero]
  let b : Fin 2 → Vec2C := ![e₁, e₂]
  have hb : ∀ m n : Fin 2, hermitianInner (b m) (b n) = if m = n then 1 else 0 := by
    intro m n
    fin_cases m <;> fin_cases n
    · change hermitianInner e₁ e₁ = 1; simpa using h11
    · change hermitianInner e₁ e₂ = 0; simpa using h12
    · change hermitianInner e₂ e₁ = 0; simpa using h21
    · change hermitianInner e₂ e₂ = 1; simpa using h22
  ext i j
  have hc := congr_fun (orthonormal_basis_complete hb (fun k ↦ if k = j then (1 : ℂ) else 0)) i
  have h1 : hermitianInner e₁ (fun k ↦ if k = j then (1 : ℂ) else 0) = starRingEnd ℂ (e₁ j) := by
    simp [hermitianInner_apply]
  have h2 : hermitianInner e₂ (fun k ↦ if k = j then (1 : ℂ) else 0) = starRingEnd ℂ (e₂ j) := by
    simp [hermitianInner_apply]
  simp only [Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, h1, h2] at hc
  simpa [Matrix.add_apply, rankOneOuter2_apply, Matrix.one_apply, mul_comm] using hc

/-- Parseval identity $|\langle e_1 \mid n(\theta) \times e_z \rangle|^2 +
|\langle e_2 \mid n(\theta) \times e_z \rangle|^2 = 1$ for orthonormal
$e_1, e_2 \in \mathbb{C}^2$. -/
theorem orthonormal2_parseval_inPlaneCrossEz {e₁ e₂ : Vec2C} (h11 : hermitianInner e₁ e₁ = 1)
    (h22 : hermitianInner e₂ e₂ = 1) (h12 : hermitianInner e₁ e₂ = 0) (θ : ℝ) :
    Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) +
      Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ)) = 1 := by
  have hcomp := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦
    hermitianInner (inPlaneCrossEz θ) (M *ᵥ inPlaneCrossEz θ))
    (orthonormal2_completeness h11 h22 h12)
  rw [Matrix.add_mulVec, rankOneOuter2_mulVec, rankOneOuter2_mulVec, Matrix.one_mulVec] at hcomp
  have hL : hermitianInner (inPlaneCrossEz θ)
      (hermitianInner e₁ (inPlaneCrossEz θ) • e₁ + hermitianInner e₂ (inPlaneCrossEz θ) • e₂) =
      (Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) : ℂ) +
        (Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ)) : ℂ) := by
    simp only [hermitianInner_apply, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      inPlaneCrossEz_zero, inPlaneCrossEz_one, Complex.normSq_eq_conj_mul_self, map_add, map_mul,
      map_neg, Complex.conj_ofReal, starRingEnd_self_apply]
    ring
  have hR : hermitianInner (inPlaneCrossEz θ) (inPlaneCrossEz θ) = 1 := by
    simp only [hermitianInner_apply, Fin.sum_univ_two, inPlaneCrossEz_zero, inPlaneCrossEz_one,
      map_neg, Complex.conj_ofReal]
    exact_mod_cast show Real.sin θ * Real.sin θ + -Real.cos θ * -Real.cos θ = 1 by
      linear_combination Real.sin_sq_add_cos_sq θ
  have hC : ((Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) +
      Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ)) : ℝ) : ℂ) = (1 : ℂ) := by
    push_cast
    rw [← hL, hcomp, hR]
  exact Complex.ofReal_injective hC

/-- Plane-wave evaluation of the vector Helmholtz operator
$\nabla \times (\varepsilon^{-1} (\nabla h \times e_z))$ for $h(x) = h_0 e^{i k n(\theta)\cdot x}$
(`eq:vector_helmholtz_1`). -/
theorem vectorHelmholtz_planeWave_eq (h₀ : ℂ) (k θ : ℝ)
    (εInv : Matrix (Fin 2) (Fin 2) ℂ) (εzzInv : ℂ) (x : Vec3R) :
    let n3 : Vec3R := ![inPlaneDir θ 0, inPlaneDir θ 1, 0]
    let h : Vec3R → ℂ := fun y ↦ h₀ * planeWavePhase k n3 y
    let ε3Inv : Mat3C :=
      Matrix.of ![![εInv 0 0, εInv 0 1, 0], ![εInv 1 0, εInv 1 1, 0], ![0, 0, εzzInv]]
    curl3DC (fun y ↦ ε3Inv *ᵥ (grad3DC h y ⨯₃ eZ3)) x =
      ((k : ℂ) ^ 2 * anisotropicIndexInvSq εInv θ * h x) • eZ3 := by
  dsimp only
  let n3 : Vec3R := ![inPlaneDir θ 0, inPlaneDir θ 1, 0]
  let h : Vec3R → ℂ := fun y ↦ h₀ * planeWavePhase k n3 y
  let ε3Inv : Mat3C :=
    Matrix.of ![![εInv 0 0, εInv 0 1, 0], ![εInv 1 0, εInv 1 1, 0], ![0, 0, εzzInv]]
  let w : Vec3C := ![(εInv *ᵥ inPlaneCrossEz θ) 0, (εInv *ᵥ inPlaneCrossEz θ) 1, 0]
  have hgrad : ∀ y : Vec3R,
      grad3DC h y = (Complex.I * (k : ℂ) * h y) • realToComplexVec n3 := fun y ↦ by
    have hs := grad3DC_smul h₀ (differentiableAt_planeWavePhase k n3 y)
    have hfun : (fun z ↦ h₀ * planeWavePhase k n3 z) = h := rfl
    rw [hfun, grad3DC_planeWavePhase] at hs
    rw [hs, smul_smul]
    congr 1
    simp only [h]; ring
  have hfield : (fun y ↦ ε3Inv *ᵥ (grad3DC h y ⨯₃ eZ3)) =
      fun y ↦ (Complex.I * (k : ℂ) * h y) • w := by
    ext y i
    rw [hgrad y]
    fin_cases i <;>
      simp [ε3Inv, w, n3, realToComplexVec_apply, cross_apply, eZ3_zero, eZ3_one, eZ3_two,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, inPlaneCrossEz_zero,
        inPlaneCrossEz_one] <;> ring
  have hdiff_h : DifferentiableAt ℝ (fun y ↦ Complex.I * (k : ℂ) * h y) x :=
    ((differentiableAt_planeWavePhase k n3 x).const_mul h₀).const_mul (Complex.I * (k : ℂ))
  have hcurl := curl3DC_smul_field hdiff_h (differentiableAt_const (c := w))
  rw [curl3DC_const, smul_zero, add_zero] at hcurl
  have hgrad2 : grad3DC (fun y ↦ Complex.I * (k : ℂ) * h y) x =
      (-((k : ℂ) ^ 2) * h x) • realToComplexVec n3 := by
    rw [grad3DC_smul (Complex.I * (k : ℂ)) ((differentiableAt_planeWavePhase k n3 x).const_mul h₀),
      hgrad x, smul_smul]
    congr 1
    calc Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * h x)
        = Complex.I ^ 2 * (k : ℂ) ^ 2 * h x := by ring
      _ = -((k : ℂ) ^ 2) * h x := by rw [Complex.I_sq]; ring
  rw [hfield, hcurl, hgrad2]
  ext i
  fin_cases i
  · simp [n3, w, realToComplexVec_apply, cross_apply, eZ3_zero]
  · simp [n3, w, realToComplexVec_apply, cross_apply, eZ3_one]
  · rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl]
    simp only [Pi.smul_apply, smul_eq_mul, cross_apply, realToComplexVec_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, eZ3_two, mul_one, anisotropicIndexInvSq_apply, hermitianInner_apply,
      Fin.sum_univ_two, Matrix.mulVec, dotProduct, inPlaneCrossEz_zero, inPlaneCrossEz_one,
      inPlaneDir_zero, inPlaneDir_one, map_neg, Complex.conj_ofReal, h, n3, w]
    ring

/-- Derivation of the crystal-optics dispersion surface (`eq:dispersion_surface`)
$(n(\theta) \times e_z)^\dagger \varepsilon_\parallel^{-1} (n(\theta) \times e_z) = (k_0 / k)^2$
from the plane-wave vector Helmholtz equation (`eq:vector_helmholtz_1`). -/
theorem dispersion_surface_of_vectorHelmholtz {h₀ : ℂ} (hh₀ : h₀ ≠ 0) {k : ℝ} (hk : k ≠ 0)
    (θ k₀ : ℝ) (εInv : Matrix (Fin 2) (Fin 2) ℂ) (εzzInv : ℂ)
    (heq : let n3 : Vec3R := ![inPlaneDir θ 0, inPlaneDir θ 1, 0]
      let h : Vec3R → ℂ := fun y ↦ h₀ * planeWavePhase k n3 y
      let ε3Inv : Mat3C :=
        Matrix.of ![![εInv 0 0, εInv 0 1, 0], ![εInv 1 0, εInv 1 1, 0], ![0, 0, εzzInv]]
      curl3DC (fun y ↦ ε3Inv *ᵥ (grad3DC h y ⨯₃ eZ3)) 0 =
        ((k₀ : ℂ) ^ 2 * h 0) • eZ3) :
    anisotropicIndexInvSq εInv θ = ((k₀ / k : ℝ) : ℂ) ^ 2 := by
  have hv := vectorHelmholtz_planeWave_eq h₀ k θ εInv εzzInv 0
  dsimp only at hv heq
  rw [hv] at heq
  have h2 := congr_fun heq 2
  simp only [Pi.smul_apply, eZ3_two, smul_eq_mul, mul_one, planeWavePhase_zero] at h2
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have h2' : (k : ℂ) ^ 2 * anisotropicIndexInvSq εInv θ * h₀ = (k₀ : ℂ) ^ 2 * h₀ := by
    simpa [mul_assoc] using h2
  have hcancel : (k : ℂ) ^ 2 * anisotropicIndexInvSq εInv θ = (k₀ : ℂ) ^ 2 :=
    mul_right_cancel₀ hh₀ h2'
  rw [Complex.ofReal_div]
  calc anisotropicIndexInvSq εInv θ
      = ((k : ℂ) ^ 2)⁻¹ * ((k : ℂ) ^ 2 * anisotropicIndexInvSq εInv θ) := by
          field_simp [hkC]
    _ = ((k : ℂ) ^ 2)⁻¹ * (k₀ : ℂ) ^ 2 := by rw [hcancel]
    _ = ((k₀ : ℂ) / (k : ℂ)) ^ 2 := by field_simp [hkC]

/-- Spectral decomposition $\varepsilon_\parallel = \varepsilon_1 e_1 \otimes e_1^\star +
\varepsilon_2 e_2 \otimes e_2^\star$ and Hermiticity of an in-plane permittivity with real
eigenvalues $\varepsilon_1, \varepsilon_2$ on an orthonormal eigenbasis $\{e_1, e_2\}$. -/
theorem permittivity_spectral_decomp {εPar : Matrix (Fin 2) (Fin 2) ℂ} {e₁ e₂ : Vec2C}
    {ε₁ ε₂ : ℝ} (h11 : hermitianInner e₁ e₁ = 1) (h22 : hermitianInner e₂ e₂ = 1)
    (h12 : hermitianInner e₁ e₂ = 0) (heig1 : εPar *ᵥ e₁ = (ε₁ : ℂ) • e₁)
    (heig2 : εPar *ᵥ e₂ = (ε₂ : ℂ) • e₂) :
    εPar = (ε₁ : ℂ) • rankOneOuter2 e₁ + (ε₂ : ℂ) • rankOneOuter2 e₂ ∧ εPar.IsHermitian := by
  have h21 : hermitianInner e₂ e₁ = 0 := by
    rw [← hermitianInner_conj_symm, h12, map_zero]
  let b : Fin 2 → Vec2C := ![e₁, e₂]
  have hb : ∀ m n : Fin 2, hermitianInner (b m) (b n) = if m = n then 1 else 0 := by
    intro m n
    fin_cases m <;> fin_cases n
    · change hermitianInner e₁ e₁ = 1; simpa using h11
    · change hermitianInner e₁ e₂ = 0; simpa using h12
    · change hermitianInner e₂ e₁ = 0; simpa using h21
    · change hermitianInner e₂ e₂ = 1; simpa using h22
  have hmul : ∀ w : Vec2C,
      εPar *ᵥ w = ((ε₁ : ℂ) • rankOneOuter2 e₁ + (ε₂ : ℂ) • rankOneOuter2 e₂) *ᵥ w := by
    intro w
    have hw := orthonormal_basis_complete hb w
    simp only [Fin.sum_univ_two, b, Matrix.cons_val_zero, Matrix.cons_val_one] at hw
    calc εPar *ᵥ w
        = εPar *ᵥ (hermitianInner e₁ w • e₁ + hermitianInner e₂ w • e₂) := by rw [hw]
      _ = hermitianInner e₁ w • (εPar *ᵥ e₁) + hermitianInner e₂ w • (εPar *ᵥ e₂) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      _ = (ε₁ : ℂ) • (hermitianInner e₁ w • e₁) + (ε₂ : ℂ) • (hermitianInner e₂ w • e₂) := by
          rw [heig1, heig2, smul_comm (hermitianInner e₁ w) (ε₁ : ℂ),
            smul_comm (hermitianInner e₂ w) (ε₂ : ℂ)]
      _ = ((ε₁ : ℂ) • rankOneOuter2 e₁ + (ε₂ : ℂ) • rankOneOuter2 e₂) *ᵥ w := by
          simp [Matrix.add_mulVec, Matrix.smul_mulVec, rankOneOuter2_mulVec]
  have hEq : εPar = (ε₁ : ℂ) • rankOneOuter2 e₁ + (ε₂ : ℂ) • rankOneOuter2 e₂ := by
    ext i j
    have hv := congr_fun (hmul (fun k ↦ if k = j then (1 : ℂ) else 0)) i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv
  refine ⟨hEq, ?_⟩
  rw [hEq, Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_def, Complex.conj_ofReal,
    (rankOneOuter2_isHermitian e₁).eq, (rankOneOuter2_isHermitian e₂).eq]

/-- Inverse permittivity spectral decomposition (`eq:permittivity_inverse`):
$\varepsilon_\parallel^{-1} = \varepsilon_1^{-1} e_1 \otimes e_1^\star +
\varepsilon_2^{-1} e_2 \otimes e_2^\star$ and Hermiticity. -/
theorem permittivityInv_spectral_decomp {εPar εInv : Matrix (Fin 2) (Fin 2) ℂ} {e₁ e₂ : Vec2C}
    {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (h11 : hermitianInner e₁ e₁ = 1)
    (h22 : hermitianInner e₂ e₂ = 1) (h12 : hermitianInner e₁ e₂ = 0)
    (heig1 : εPar *ᵥ e₁ = (ε₁ : ℂ) • e₁) (heig2 : εPar *ᵥ e₂ = (ε₂ : ℂ) • e₂)
    (hinv : εPar * εInv = 1) :
    εInv = ((ε₁ : ℂ)⁻¹) • rankOneOuter2 e₁ + ((ε₂ : ℂ)⁻¹) • rankOneOuter2 e₂ ∧
      εInv.IsHermitian := by
  have hinvL : εInv * εPar = 1 := mul_eq_one_comm.mp hinv
  have hε₁C : (ε₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε₁
  have hε₂C : (ε₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε₂
  have hi1 : εInv *ᵥ e₁ = ((ε₁⁻¹ : ℝ) : ℂ) • e₁ := by
    have h := congr_arg (fun v : Vec2C ↦ (ε₁ : ℂ)⁻¹ • (εInv *ᵥ v)) heig1
    rw [Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hε₁C, one_smul] at h
    simpa [Complex.ofReal_inv] using h.symm
  have hi2 : εInv *ᵥ e₂ = ((ε₂⁻¹ : ℝ) : ℂ) • e₂ := by
    have h := congr_arg (fun v : Vec2C ↦ (ε₂ : ℂ)⁻¹ • (εInv *ᵥ v)) heig2
    rw [Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hε₂C, one_smul] at h
    simpa [Complex.ofReal_inv] using h.symm
  simpa [Complex.ofReal_inv] using permittivity_spectral_decomp h11 h22 h12 hi1 hi2

/-- Conjugate-first outer product $e^\star \otimes e = (e \otimes e^\star)^T$ on $\mathbb{C}^2$
from line 889. -/
def rankOneOuter2Conj (e : Vec2C) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ starRingEnd ℂ (e i) * e j

lemma rankOneOuter2Conj_def :
    rankOneOuter2Conj = fun e : Vec2C ↦ Matrix.of fun i j ↦ starRingEnd ℂ (e i) * e j := by
  rfl

@[simp, grind =]
lemma rankOneOuter2Conj_apply (e : Vec2C) (i j : Fin 2) :
    rankOneOuter2Conj e i j = starRingEnd ℂ (e i) * e j := by rfl

/-- The conjugate-first outer product `rankOneOuter2Conj e` equals `(rankOneOuter2 e)ᵀ`. -/
theorem rankOneOuter2Conj_eq_transpose (e : Vec2C) :
    rankOneOuter2Conj e = (rankOneOuter2 e)ᵀ := by
  ext i j
  simp [rankOneOuter2Conj_apply, rankOneOuter2_apply, mul_comm]

/-- Because $I_2^T = I_2$, the unweighted completeness sum of line 889
$e_1^\star \otimes e_1 + e_2^\star \otimes e_2 = I_2$ still holds for any orthonormal basis. -/
theorem orthonormal2_conj_completeness {e₁ e₂ : Vec2C} (h11 : hermitianInner e₁ e₁ = 1)
    (h22 : hermitianInner e₂ e₂ = 1) (h12 : hermitianInner e₁ e₂ = 0) :
    rankOneOuter2Conj e₁ + rankOneOuter2Conj e₂ = 1 := by
  rw [rankOneOuter2Conj_eq_transpose, rankOneOuter2Conj_eq_transpose, ← Matrix.transpose_add,
    orthonormal2_completeness h11 h22 h12, Matrix.transpose_one]

/-- Discrepancy of line 889: for $e_+ = \frac{1}{\sqrt{2}}(1, i)$, the transposed outer product
`rankOneOuter2Conj ePlus2` annihilates `ePlus2` instead of projecting onto it. -/
theorem rankOneOuter2Conj_ePlus2_mulVec_self :
    rankOneOuter2Conj ePlus2 *ᵥ ePlus2 = 0 ∧
      rankOneOuter2Conj ePlus2 *ᵥ ePlus2 ≠ ePlus2 ∧
      rankOneOuter2 ePlus2 *ᵥ ePlus2 = ePlus2 := by
  have h2C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hzero : rankOneOuter2Conj ePlus2 *ᵥ ePlus2 = 0 := by
    ext i
    fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rankOneOuter2Conj_apply,
        ePlus2_zero, ePlus2_one, Pi.zero_apply]
      ring_nf
      rw [Complex.I_sq]
      ring
  have hne_e : ePlus2 ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp only [ePlus2_zero, Pi.zero_apply, inv_eq_zero] at h0
    exact hrt2 h0
  have hproj : rankOneOuter2 ePlus2 *ᵥ ePlus2 = ePlus2 := by
    have hinner : hermitianInner ePlus2 ePlus2 = 1 := by
      simp only [hermitianInner_apply, Fin.sum_univ_two, ePlus2_zero, ePlus2_one, map_mul,
        map_inv₀, Complex.conj_ofReal, Complex.conj_I]
      field_simp [hrt2]
      rw [h2C]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [rankOneOuter2_mulVec, hinner, one_smul]
  exact ⟨hzero, by rw [hzero]; exact hne_e.symm, hproj⟩

/-- Counterexample showing lines 881 and 889 disagree on weighted projectors: replacing
$e_i \otimes e_i^\star$ by $e_i^\star \otimes e_i$ maps $e_+$ to $\varepsilon_2^{-1} e_+$
instead of $\varepsilon_1^{-1} e_+$, differing from $\varepsilon_\parallel^{-1}$ whenever
$\varepsilon_1 \neq \varepsilon_2$. -/
theorem rankOneOuter2Conj_eigenvalue_swap_counterexample {ε₁ ε₂ : ℝ} (hne : ε₁ ≠ ε₂) :
    let εInv : Matrix (Fin 2) (Fin 2) ℂ :=
      ((ε₁ : ℂ)⁻¹) • rankOneOuter2 ePlus2 + ((ε₂ : ℂ)⁻¹) • rankOneOuter2 eMinus2
    let εInvConj : Matrix (Fin 2) (Fin 2) ℂ :=
      ((ε₁ : ℂ)⁻¹) • rankOneOuter2Conj ePlus2 + ((ε₂ : ℂ)⁻¹) • rankOneOuter2Conj eMinus2
    εInvConj *ᵥ ePlus2 = ((ε₂ : ℂ)⁻¹) • ePlus2 ∧
      εInv *ᵥ ePlus2 = ((ε₁ : ℂ)⁻¹) • ePlus2 ∧
      εInvConj *ᵥ ePlus2 ≠ εInv *ᵥ ePlus2 ∧
      εInvConj ≠ εInv := by
  dsimp only
  have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hcm : rankOneOuter2Conj eMinus2 *ᵥ ePlus2 = ePlus2 := by
    ext i
    match i with
    | 0 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rankOneOuter2Conj_apply,
        eMinus2_zero, eMinus2_one, ePlus2_zero, ePlus2_one, map_inv₀, Complex.conj_ofReal]
      field_simp [hrt2]
      rw [h2C]
      ring_nf
      rw [Complex.I_sq]
      ring
    | 1 =>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rankOneOuter2Conj_apply,
        eMinus2_zero, eMinus2_one, ePlus2_zero, ePlus2_one, map_mul, map_neg, map_inv₀,
        Complex.conj_ofReal, Complex.conj_I]
      field_simp [hrt2]
      rw [h2C]
      ring_nf
      rw [Complex.I_sq]
      ring
  have hconj : (((ε₁ : ℂ)⁻¹) • rankOneOuter2Conj ePlus2 +
      ((ε₂ : ℂ)⁻¹) • rankOneOuter2Conj eMinus2) *ᵥ ePlus2 = ((ε₂ : ℂ)⁻¹) • ePlus2 := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      rankOneOuter2Conj_ePlus2_mulVec_self.1, smul_zero, zero_add, hcm]
  have hstd : (((ε₁ : ℂ)⁻¹) • rankOneOuter2 ePlus2 +
      ((ε₂ : ℂ)⁻¹) • rankOneOuter2 eMinus2) *ᵥ ePlus2 = ((ε₁ : ℂ)⁻¹) • ePlus2 := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      rankOneOuter2_mulVec, rankOneOuter2_mulVec]
    have h11 : hermitianInner ePlus2 ePlus2 = 1 := by
      simp only [hermitianInner_apply, Fin.sum_univ_two, ePlus2_zero, ePlus2_one, map_mul,
        map_inv₀, Complex.conj_ofReal, Complex.conj_I]
      field_simp [hrt2]; rw [h2C]; ring_nf; rw [Complex.I_sq]; ring
    have h21 : hermitianInner eMinus2 ePlus2 = 0 := by
      simp only [hermitianInner_apply, Fin.sum_univ_two, eMinus2_zero, eMinus2_one, ePlus2_zero,
        ePlus2_one, map_mul, map_neg, map_inv₀, Complex.conj_ofReal, Complex.conj_I]
      ring_nf; rw [Complex.I_sq]; ring
    rw [h11, h21, one_smul, zero_smul, smul_zero, add_zero]
  have hvec_ne : ((ε₂ : ℂ)⁻¹) • ePlus2 ≠ ((ε₁ : ℂ)⁻¹) • ePlus2 := by
    intro h
    have h0 := congr_fun h 0
    simp only [Pi.smul_apply, smul_eq_mul, ePlus2_zero] at h0
    have hinv : (ε₂ : ℂ)⁻¹ = (ε₁ : ℂ)⁻¹ :=
      mul_right_cancel₀ (inv_ne_zero hrt2) h0
    have hC : (ε₂ : ℂ) = (ε₁ : ℂ) := inv_injective hinv
    exact hne (Complex.ofReal_injective hC).symm
  have hmat_ne : (((ε₁ : ℂ)⁻¹) • rankOneOuter2Conj ePlus2 +
      ((ε₂ : ℂ)⁻¹) • rankOneOuter2Conj eMinus2) ≠
      (((ε₁ : ℂ)⁻¹) • rankOneOuter2 ePlus2 + ((ε₂ : ℂ)⁻¹) • rankOneOuter2 eMinus2) := by
    intro hmat
    apply hvec_ne
    rw [← hconj, ← hstd, hmat]
  exact ⟨hconj, hstd, by rw [hconj, hstd]; exact hvec_ne, hmat_ne⟩

/-- Positivity of `anisotropicRefractiveIndex` for positive eigenvalues
$\varepsilon_1, \varepsilon_2$ and an orthonormal eigenbasis $\{e_1, e_2\}$. -/
theorem anisotropicRefractiveIndex_pos {e₁ e₂ : Vec2C} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (h11 : hermitianInner e₁ e₁ = 1)
    (h22 : hermitianInner e₂ e₂ = 1) (h12 : hermitianInner e₁ e₂ = 0) (θ : ℝ) :
    0 < anisotropicRefractiveIndex ε₁ ε₂ e₁ e₂ θ := by
  have hp := orthonormal2_parseval_inPlaneCrossEz h11 h22 h12 θ
  have hn1 := Complex.normSq_nonneg (hermitianInner e₁ (inPlaneCrossEz θ))
  have hn2 := Complex.normSq_nonneg (hermitianInner e₂ (inPlaneCrossEz θ))
  have hden : 0 < ε₂ * Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) +
      ε₁ * Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ)) := by
    have hmin : min ε₁ ε₂ ≤ ε₂ * Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) +
        ε₁ * Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ)) := by
      nlinarith [min_le_left ε₁ ε₂, min_le_right ε₁ ε₂]
    exact lt_of_lt_of_le (lt_min hε₁ hε₂) hmin
  rw [anisotropicRefractiveIndex_apply]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos hε₁ hε₂) hden)

/-- Exact equivalence between the spectral formula `anisotropicRefractiveIndex`
(`eq:index_function`) and the dispersion-surface quadratic form `anisotropicIndexInvSq`
(`eq:dispersion_surface`). -/
theorem anisotropicRefractiveIndex_inv_sq_eq {εInv : Matrix (Fin 2) (Fin 2) ℂ} {e₁ e₂ : Vec2C}
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (h11 : hermitianInner e₁ e₁ = 1)
    (h22 : hermitianInner e₂ e₂ = 1) (h12 : hermitianInner e₁ e₂ = 0)
    (hεInv : εInv = ((ε₁ : ℂ)⁻¹) • rankOneOuter2 e₁ + ((ε₂ : ℂ)⁻¹) • rankOneOuter2 e₂)
    (θ : ℝ) :
    ((anisotropicRefractiveIndex ε₁ ε₂ e₁ e₂ θ : ℝ) ^ 2 : ℂ)⁻¹ = anisotropicIndexInvSq εInv θ := by
  have hp := orthonormal2_parseval_inPlaneCrossEz h11 h22 h12 θ
  have hn1 := Complex.normSq_nonneg (hermitianInner e₁ (inPlaneCrossEz θ))
  have hn2 := Complex.normSq_nonneg (hermitianInner e₂ (inPlaneCrossEz θ))
  have hden_pos : 0 < ε₂ * Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) +
      ε₁ * Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ)) := by
    nlinarith [min_le_left ε₁ ε₂, min_le_right ε₁ ε₂, lt_min hε₁ hε₂]
  have hsq : (anisotropicRefractiveIndex ε₁ ε₂ e₁ e₂ θ) ^ 2 = (ε₁ * ε₂) /
      (ε₂ * Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) +
        ε₁ * Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ))) := by
    rw [anisotropicRefractiveIndex_apply]
    exact Real.sq_sqrt (div_nonneg (mul_pos hε₁ hε₂).le hden_pos.le)
  have hquad : anisotropicIndexInvSq εInv θ =
      ((ε₁ : ℂ)⁻¹) * (Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) : ℂ) +
        ((ε₂ : ℂ)⁻¹) * (Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ)) : ℂ) := by
    rw [anisotropicIndexInvSq_apply, hεInv, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, rankOneOuter2_mulVec, rankOneOuter2_mulVec, smul_smul, smul_smul]
    simp only [hermitianInner_apply, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Complex.normSq_eq_conj_mul_self]
    ring
  rw [← Complex.ofReal_pow, hsq, hquad, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_mul]
  have hε₁C : (ε₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε₁.ne'
  have hε₂C : (ε₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε₂.ne'
  field_simp [hε₁C, hε₂C]

/-- Magnitude-squared identity $|(e \times e_z) \cdot n(\theta)|^2 =
|\langle e_\parallel \mid n(\theta) \times e_z \rangle|^2$ connecting the determinant form
in `eq:index_function` to `hermitianInner`. -/
theorem normSq_cross_eZ3_dot_inPlaneDir_eq (e : Vec2C) (θ : ℝ) :
    let e3 : Vec3C := ![e 0, e 1, 0]
    let n3 : Vec3C := realToComplexVec ![inPlaneDir θ 0, inPlaneDir θ 1, 0]
    Complex.normSq ((e3 ⨯₃ eZ3) ⬝ᵥ n3) =
      Complex.normSq (hermitianInner e (inPlaneCrossEz θ)) := by
  have hconj : Complex.normSq ((![e 0, e 1, 0] ⨯₃ eZ3) ⬝ᵥ
      realToComplexVec ![inPlaneDir θ 0, inPlaneDir θ 1, 0]) =
      Complex.normSq (-starRingEnd ℂ (hermitianInner e (inPlaneCrossEz θ))) := by
    congr 1
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, eZ3_zero,
      eZ3_one, eZ3_two, realToComplexVec_apply, hermitianInner_apply, Fin.sum_univ_two,
      inPlaneCrossEz_zero, inPlaneCrossEz_one, inPlaneDir_zero, inPlaneDir_one, map_add, map_mul,
      map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
    ring
  dsimp only
  rw [hconj, Complex.normSq_neg, Complex.normSq_conj]

/-- Isotropic limit (`eq:index_function` discussion): when $\varepsilon_1 = \varepsilon_2 =
\varepsilon \ge 0$ and $\{e_1, e_2\}$ is orthonormal, $n(\theta) = \sqrt{\varepsilon}$
independently of $\theta$. -/
theorem anisotropicRefractiveIndex_isotropic {e₁ e₂ : Vec2C} {ε : ℝ} (hε : 0 ≤ ε)
    (h11 : hermitianInner e₁ e₁ = 1) (h22 : hermitianInner e₂ e₂ = 1)
    (h12 : hermitianInner e₁ e₂ = 0) (θ : ℝ) :
    anisotropicRefractiveIndex ε ε e₁ e₂ θ = Real.sqrt ε := by
  have hp := orthonormal2_parseval_inPlaneCrossEz h11 h22 h12 θ
  rw [anisotropicRefractiveIndex_apply, ← mul_add, hp, mul_one]
  rcases eq_or_lt_of_le hε with rfl | hpos
  · simp
  · rw [mul_div_cancel_right₀ _ hpos.ne']

/-! ### Real Uniaxial Crystal, Hyperbolic Regime, and Lines 894–895 Erratum -/

/-- Exact uniaxial dispersion formula for $e_1 = (1, 0), e_2 = (0, 1)$:
$n(\theta) = \sqrt{\frac{\varepsilon_1 \varepsilon_2}{\varepsilon_2 \sin^2\theta +
\varepsilon_1 \cos^2\theta}}$. -/
theorem uniaxial_anisotropicRefractiveIndex_eq (ε₁ ε₂ θ : ℝ) :
    anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) θ =
      Real.sqrt ((ε₁ * ε₂) / (ε₂ * Real.sin θ ^ 2 + ε₁ * Real.cos θ ^ 2)) := by
  have h1 : Complex.normSq (hermitianInner (![1, 0] : Vec2C) (inPlaneCrossEz θ)) =
      Real.sin θ ^ 2 := by
    simp only [hermitianInner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_one, map_zero, one_mul, zero_mul, add_zero, inPlaneCrossEz_zero]
    rw [Complex.normSq_ofReal, sq]
  have h2 : Complex.normSq (hermitianInner (![0, 1] : Vec2C) (inPlaneCrossEz θ)) =
      Real.cos θ ^ 2 := by
    simp only [hermitianInner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_zero, map_one, zero_mul, one_mul, zero_add, inPlaneCrossEz_one, Complex.normSq_neg]
    rw [Complex.normSq_ofReal, sq]
  rw [anisotropicRefractiveIndex_apply, h1, h2]

/-- Principal-axis value along $x$ ($\theta = 0$) for the uniaxial crystal:
$n(0) = \sqrt{\varepsilon_2}$ when $\varepsilon_1 > 0$. -/
theorem uniaxial_anisotropicRefractiveIndex_zero {ε₁ ε₂ : ℝ} (hε₁ : ε₁ ≠ 0) :
    anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) 0 = Real.sqrt ε₂ := by
  rw [uniaxial_anisotropicRefractiveIndex_eq, Real.sin_zero, Real.cos_zero]
  simp [hε₁]

/-- Principal-axis value along $y$ ($\theta = \pi/2$) for the uniaxial crystal:
$n(\pi/2) = \sqrt{\varepsilon_1}$ when $\varepsilon_2 > 0$. -/
theorem uniaxial_anisotropicRefractiveIndex_pi_div_two {ε₁ ε₂ : ℝ} (hε₂ : ε₂ ≠ 0) :
    anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) (Real.pi / 2) =
      Real.sqrt ε₁ := by
  rw [uniaxial_anisotropicRefractiveIndex_eq, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp [hε₂]

/-- Elliptical dispersion bounds $\sqrt{\varepsilon_1} \le n(\theta) \le \sqrt{\varepsilon_2}$
for $0 < \varepsilon_1 \le \varepsilon_2$. -/
theorem uniaxial_anisotropicRefractiveIndex_bounds {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂)
    (θ : ℝ) :
    Real.sqrt ε₁ ≤ anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) θ ∧
      anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) θ ≤ Real.sqrt ε₂ := by
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hle
  rw [uniaxial_anisotropicRefractiveIndex_eq]
  have hcs := Real.sin_sq_add_cos_sq θ
  have hden_lo : ε₁ ≤ ε₂ * Real.sin θ ^ 2 + ε₁ * Real.cos θ ^ 2 := by
    nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
  have hden_hi : ε₂ * Real.sin θ ^ 2 + ε₁ * Real.cos θ ^ 2 ≤ ε₂ := by
    nlinarith [sq_nonneg (Real.sin θ), sq_nonneg (Real.cos θ)]
  have hden_pos : 0 < ε₂ * Real.sin θ ^ 2 + ε₁ * Real.cos θ ^ 2 := lt_of_lt_of_le hε₁ hden_lo
  constructor <;> apply Real.sqrt_le_sqrt
  · rw [le_div_iff₀ hden_pos]
    nlinarith
  · rw [div_le_iff₀ hden_pos]
    nlinarith

/-- Hyperbolic regime ($\varepsilon_1 < 0 < \varepsilon_2$): for diagonal $\varepsilon^{-1} =
\mathrm{diag}(\varepsilon_1^{-1}, \varepsilon_2^{-1})$, the quadratic form
`anisotropicIndexInvSq` is positive along $x$ ($\theta = 0$) and negative along $y$
($\theta = \pi/2$), matching Figure 17(c). -/
theorem hyperbolic_anisotropicIndexInvSq_axis_signs {ε₁ ε₂ : ℝ} (hε₁ : ε₁ < 0) (hε₂ : 0 < ε₂) :
    let εInv : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![((ε₁ : ℂ)⁻¹), 0], ![0, ((ε₂ : ℂ)⁻¹)]]
    0 < (anisotropicIndexInvSq εInv 0).re ∧
      (anisotropicIndexInvSq εInv (Real.pi / 2)).re < 0 := by
  dsimp only
  suffices h : (anisotropicIndexInvSq (Matrix.of ![![((ε₁ : ℂ)⁻¹), 0], ![0, ((ε₂ : ℂ)⁻¹)]]) 0).re =
      ε₂⁻¹ ∧ (anisotropicIndexInvSq (Matrix.of ![![((ε₁ : ℂ)⁻¹), 0], ![0, ((ε₂ : ℂ)⁻¹)]])
        (Real.pi / 2)).re = ε₁⁻¹ by
    rw [h.1, h.2]; exact ⟨inv_pos.mpr hε₂, inv_lt_zero.mpr hε₁⟩
  simp [anisotropicIndexInvSq_apply, hermitianInner_apply, Fin.sum_univ_two, dotProduct,
    inPlaneCrossEz_zero, inPlaneCrossEz_one]

/-- Erratum verification for lines 894–895 (`eq:index_function` cases) and Figure 17(b):
as $\varepsilon_1 \to 0^+$ with fixed $\varepsilon_2 > 0$, propagation along $x$ ($\theta = 0$)
stays fixed at $n(0) = \sqrt{\varepsilon_2} \neq 0$ (disproving the $\to 0$ label in line 894),
while propagation along $y$ ($\theta = \pi/2$) satisfies $n(\pi/2) = \sqrt{\varepsilon_1} \to 0$
(disproving the $\neq 0$ label in line 895). -/
theorem uniaxial_zero_index_erratum {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    (∀ ε₁ : ℝ, 0 < ε₁ →
        anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) 0 = Real.sqrt ε₂) ∧
      Real.sqrt ε₂ ≠ 0 ∧
      Tendsto (fun ε₁ ↦ anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) 0)
        (𝓝[>] 0) (𝓝 (Real.sqrt ε₂)) ∧
      ¬ Tendsto (fun ε₁ ↦ anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) 0)
        (𝓝[>] 0) (𝓝 0) ∧
      (∀ ε₁ : ℝ, 0 < ε₁ →
        anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) (Real.pi / 2) =
          Real.sqrt ε₁) ∧
      Tendsto (fun ε₁ ↦
        anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) (Real.pi / 2))
        (𝓝[>] 0) (𝓝 0) := by
  have hx_eq : ∀ ε₁ : ℝ, 0 < ε₁ →
      anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) 0 = Real.sqrt ε₂ :=
    fun ε₁ hε₁ ↦ uniaxial_anisotropicRefractiveIndex_zero hε₁.ne'
  have hy_eq : ∀ ε₁ : ℝ, 0 < ε₁ →
      anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) (Real.pi / 2) =
        Real.sqrt ε₁ :=
    fun _ _ ↦ uniaxial_anisotropicRefractiveIndex_pi_div_two hε₂.ne'
  have hsqrt_ne : Real.sqrt ε₂ ≠ 0 := (Real.sqrt_pos.mpr hε₂).ne'
  have htend_x : Tendsto
      (fun ε₁ ↦ anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) 0)
      (𝓝[>] 0) (𝓝 (Real.sqrt ε₂)) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with ε₁ (hε₁ : 0 < ε₁)
    exact (hx_eq ε₁ hε₁).symm
  have hnot_x : ¬ Tendsto
      (fun ε₁ ↦ anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) 0)
      (𝓝[>] 0) (𝓝 0) := fun h0 ↦ hsqrt_ne (tendsto_nhds_unique htend_x h0)
  have htend_y : Tendsto (fun ε₁ ↦
      anisotropicRefractiveIndex ε₁ ε₂ (![1, 0] : Vec2C) (![0, 1] : Vec2C) (Real.pi / 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hsqrt0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine Tendsto.congr' ?_ hsqrt0
    filter_upwards [self_mem_nhdsWithin] with ε₁ (hε₁ : 0 < ε₁)
    exact (hy_eq ε₁ hε₁).symm
  exact ⟨hx_eq, hsqrt_ne, htend_x, hnot_x, hy_eq, htend_y⟩

/-- Concrete Figure 17(b) values at $\varepsilon_2 = 2, \varepsilon_1 = 1/100$:
$n(0) = \sqrt{2} \neq 0$ while $n(\pi/2) = 1/10$. -/
theorem fig17b_uniaxial_values :
    anisotropicRefractiveIndex (1 / 100) 2 (![1, 0] : Vec2C) (![0, 1] : Vec2C) 0 = Real.sqrt 2 ∧
      anisotropicRefractiveIndex (1 / 100) 2 (![1, 0] : Vec2C) (![0, 1] : Vec2C) (Real.pi / 2) =
        1 / 10 := by
  refine ⟨uniaxial_anisotropicRefractiveIndex_zero (by norm_num), ?_⟩
  rw [uniaxial_anisotropicRefractiveIndex_pi_div_two (by norm_num)]
  rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Complex Eigenvectors, Uniform Zero-Index Limit, and Interface Modes -/

/-- A vector $e_1 \in \mathbb{C}^2$ satisfies $\mathrm{Im}(e_{1,0} \overline{e_{1,1}}) \neq 0$
if and only if it is not a complex scalar multiple of any real vector $v \in \mathbb{R}^2$. -/
theorem im_mul_conj_ne_zero_iff_not_real_collinear (e₁ : Vec2C) :
    (e₁ 0 * starRingEnd ℂ (e₁ 1)).im ≠ 0 ↔
      ¬ ∃ (c : ℂ) (v : Vec2R), e₁ = c • (fun i ↦ (v i : ℂ)) := by
  constructor
  · intro him ⟨c, v, he⟩
    apply him
    have h0 : e₁ 0 = c * (v 0 : ℂ) := by simpa using congr_fun he 0
    have h1 : e₁ 1 = c * (v 1 : ℂ) := by simpa using congr_fun he 1
    rw [h0, h1, map_mul, Complex.conj_ofReal]
    have hprod : c * (v 0 : ℂ) * (starRingEnd ℂ c * (v 1 : ℂ)) =
        ((Complex.normSq c * (v 0 * v 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      push_cast; ring
    rw [hprod, Complex.ofReal_im]
  · intro hnot him
    apply hnot
    by_cases h1 : e₁ 1 = 0
    · refine ⟨e₁ 0, ![1, 0], ?_⟩
      ext i; fin_cases i <;> simp [h1]
    · set r : ℝ := (e₁ 0 * starRingEnd ℂ (e₁ 1)).re / Complex.normSq (e₁ 1)
      have hn1 : Complex.normSq (e₁ 1) ≠ 0 := (Complex.normSq_pos.mpr h1).ne'
      have hre : e₁ 0 * starRingEnd ℂ (e₁ 1) =
          ((e₁ 0 * starRingEnd ℂ (e₁ 1)).re : ℂ) := by
        apply Complex.ext <;> simp [him]
      have h0 : e₁ 0 = e₁ 1 * (r : ℂ) := by
        have hmul : e₁ 0 * (e₁ 1 * starRingEnd ℂ (e₁ 1)) =
            e₁ 1 * ((e₁ 0 * starRingEnd ℂ (e₁ 1)).re : ℂ) := by
          calc e₁ 0 * (e₁ 1 * starRingEnd ℂ (e₁ 1))
              = e₁ 1 * (e₁ 0 * starRingEnd ℂ (e₁ 1)) := by ring
            _ = e₁ 1 * ((e₁ 0 * starRingEnd ℂ (e₁ 1)).re : ℂ) := by rw [← hre]
        rw [Complex.mul_conj] at hmul
        have hn1C : (Complex.normSq (e₁ 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn1
        simp only [r, Complex.ofReal_div]
        field_simp [hn1C]
        linear_combination hmul
      refine ⟨e₁ 1, ![r, 1], ?_⟩
      ext i; fin_cases i <;> simp [h0]

/-- Uniform positive lower bound on $|\langle e_1 \mid n(\theta) \times e_z \rangle|^2$ whenever
$\mathrm{Im}(e_{1,0} \overline{e_{1,1}}) \neq 0$. -/
theorem complex_eigenvector_normSq_lower_bound {e₁ : Vec2C}
    (he : (e₁ 0 * starRingEnd ℂ (e₁ 1)).im ≠ 0) :
    let c₀ : ℝ := (e₁ 0 * starRingEnd ℂ (e₁ 1)).im ^ 2 /
      (Complex.normSq (e₁ 0) + Complex.normSq (e₁ 1))
    0 < c₀ ∧ ∀ θ : ℝ, c₀ ≤ Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) := by
  dsimp only
  set A : ℝ := Complex.normSq (e₁ 0)
  set B : ℝ := Complex.normSq (e₁ 1)
  set D : ℝ := (e₁ 0 * starRingEnd ℂ (e₁ 1)).re
  set K : ℝ := (e₁ 0 * starRingEnd ℂ (e₁ 1)).im
  have hAB : A * B = D ^ 2 + K ^ 2 := by
    have hmul : Complex.normSq (e₁ 0 * starRingEnd ℂ (e₁ 1)) = A * B := by
      rw [Complex.normSq_mul, Complex.normSq_conj]
    rw [Complex.normSq_apply] at hmul
    simpa [D, K, sq] using hmul.symm
  have hAB_pos : 0 < A * B := by nlinarith [sq_pos_of_ne_zero he]
  have hA_nonneg : 0 ≤ A := Complex.normSq_nonneg _
  have hB_nonneg : 0 ≤ B := Complex.normSq_nonneg _
  have hsum_pos : 0 < A + B := by
    by_contra h
    have h0 : A + B = 0 := le_antisymm (not_lt.mp h) (add_nonneg hA_nonneg hB_nonneg)
    have hA0 : A = 0 := by linarith
    rw [hA0, zero_mul] at hAB_pos
    exact lt_irrefl 0 hAB_pos
  refine ⟨div_pos (sq_pos_of_ne_zero he) hsum_pos, fun θ ↦ ?_⟩
  set s : ℝ := Real.sin θ
  set c : ℝ := Real.cos θ
  have hQ : Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) =
      A * s ^ 2 - 2 * D * s * c + B * c ^ 2 := by
    have hinner : hermitianInner e₁ (inPlaneCrossEz θ) =
        starRingEnd ℂ (e₁ 0) * (s : ℂ) - starRingEnd ℂ (e₁ 1) * (c : ℂ) := by
      simp [hermitianInner_apply, Fin.sum_univ_two, inPlaneCrossEz_zero, inPlaneCrossEz_one, s, c]
      ring
    have hns : ((Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) : ℝ) : ℂ) =
        ((A * s ^ 2 - 2 * D * s * c + B * c ^ 2 : ℝ) : ℂ) := by
      have hA_eq : (A : ℂ) = starRingEnd ℂ (e₁ 0) * e₁ 0 := by
        simp [A, Complex.normSq_eq_conj_mul_self]
      have hB_eq : (B : ℂ) = starRingEnd ℂ (e₁ 1) * e₁ 1 := by
        simp [B, Complex.normSq_eq_conj_mul_self]
      have hD_eq : 2 * (D : ℂ) =
          e₁ 0 * starRingEnd ℂ (e₁ 1) + starRingEnd ℂ (e₁ 0) * e₁ 1 := by
        have hre := Complex.re_eq_add_conj (e₁ 0 * starRingEnd ℂ (e₁ 1))
        simp only [map_mul, starRingEnd_self_apply] at hre
        linear_combination 2 * hre
      rw [Complex.normSq_eq_conj_mul_self, hinner]
      calc starRingEnd ℂ (starRingEnd ℂ (e₁ 0) * (s : ℂ) - starRingEnd ℂ (e₁ 1) * (c : ℂ)) *
            (starRingEnd ℂ (e₁ 0) * (s : ℂ) - starRingEnd ℂ (e₁ 1) * (c : ℂ))
          = (e₁ 0 * (s : ℂ) - e₁ 1 * (c : ℂ)) *
              (starRingEnd ℂ (e₁ 0) * (s : ℂ) - starRingEnd ℂ (e₁ 1) * (c : ℂ)) := by
              simp only [map_sub, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
        _ = (s : ℂ) ^ 2 * (starRingEnd ℂ (e₁ 0) * e₁ 0) -
              (s : ℂ) * (c : ℂ) * (e₁ 0 * starRingEnd ℂ (e₁ 1) + starRingEnd ℂ (e₁ 0) * e₁ 1) +
              (c : ℂ) ^ 2 * (starRingEnd ℂ (e₁ 1) * e₁ 1) := by ring
        _ = ((A * s ^ 2 - 2 * D * s * c + B * c ^ 2 : ℝ) : ℂ) := by
              rw [← hA_eq, ← hB_eq, ← hD_eq]; push_cast; ring
    exact Complex.ofReal_injective hns
  rw [hQ, div_le_iff₀ hsum_pos]
  have htrig : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hid : (A * s ^ 2 - 2 * D * s * c + B * c ^ 2) * (A + B) =
      (A * s - D * c) ^ 2 + (B * c - D * s) ^ 2 + K ^ 2 * (s ^ 2 + c ^ 2) := by
    linear_combination (s ^ 2 + c ^ 2) * hAB
  rw [hid, htrig, mul_one]
  nlinarith [sq_nonneg (A * s - D * c), sq_nonneg (B * c - D * s)]

/-- Uniform upper bound $0 \le n(\theta) \le \sqrt{\varepsilon_1 / c_0}$ when
$|\langle e_1 \mid n(\theta) \times e_z \rangle|^2 \ge c_0 > 0$. -/
theorem complex_eigenvector_uniform_zero_index_bound {e₁ e₂ : Vec2C} {c₀ ε₁ ε₂ : ℝ}
    (hc₀ : 0 < c₀) (hbd : ∀ θ : ℝ, c₀ ≤ Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)))
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (θ : ℝ) :
    0 ≤ anisotropicRefractiveIndex ε₁ ε₂ e₁ e₂ θ ∧
      anisotropicRefractiveIndex ε₁ ε₂ e₁ e₂ θ ≤ Real.sqrt (ε₁ / c₀) := by
  rw [anisotropicRefractiveIndex_apply]
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt ?_⟩
  have hn2 := Complex.normSq_nonneg (hermitianInner e₂ (inPlaneCrossEz θ))
  have hden : ε₂ * c₀ ≤ ε₂ * Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) +
      ε₁ * Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ)) := by
    nlinarith [hbd θ]
  have hden_pos : 0 < ε₂ * Complex.normSq (hermitianInner e₁ (inPlaneCrossEz θ)) +
      ε₁ * Complex.normSq (hermitianInner e₂ (inPlaneCrossEz θ)) :=
    lt_of_lt_of_le (mul_pos hε₂ hc₀) hden
  rw [div_le_div_iff₀ hden_pos hc₀]
  nlinarith

/-- Uniform zero-index limit for complex eigenvectors (`lines 900-901`): for any fixed
$\varepsilon_2 > 0$ and any $e_1$ with $\mathrm{Im}(e_{1,0}\overline{e_{1,1}}) \neq 0$,
$n(\theta) \to 0$ uniformly in $\theta$ as $\varepsilon_1 \to 0^+$. -/
theorem complex_eigenvector_zero_index_uniform {e₁ e₂ : Vec2C}
    (he : (e₁ 0 * starRingEnd ℂ (e₁ 1)).im ≠ 0) {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    (∀ δ : ℝ, 0 < δ → ∀ᶠ ε₁ in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
        anisotropicRefractiveIndex ε₁ ε₂ e₁ e₂ θ < δ) ∧
      ∀ θ : ℝ, Tendsto (fun ε₁ ↦ anisotropicRefractiveIndex ε₁ ε₂ e₁ e₂ θ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨hc₀, hbd⟩ := complex_eigenvector_normSq_lower_bound he
  set c₀ := (e₁ 0 * starRingEnd ℂ (e₁ 1)).im ^ 2 /
    (Complex.normSq (e₁ 0) + Complex.normSq (e₁ 1))
  have hunif : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε₁ in 𝓝[>] (0 : ℝ), ∀ θ : ℝ,
      anisotropicRefractiveIndex ε₁ ε₂ e₁ e₂ θ < δ := by
    intro δ hδ
    have hlt : ∀ᶠ ε₁ in 𝓝[>] (0 : ℝ), ε₁ < c₀ * δ ^ 2 := by
      have hpos : 0 < c₀ * δ ^ 2 := mul_pos hc₀ (sq_pos_of_pos hδ)
      exact nhdsWithin_le_nhds (eventually_lt_nhds hpos)
    filter_upwards [self_mem_nhdsWithin, hlt] with ε₁ (hε₁ : 0 < ε₁) hε_lt θ
    have hle := (complex_eigenvector_uniform_zero_index_bound (e₂ := e₂) hc₀ hbd hε₁ hε₂ θ).2
    have hrt : Real.sqrt (ε₁ / c₀) < δ := by
      rw [Real.sqrt_lt' hδ, div_lt_iff₀ hc₀]
      linarith
    exact lt_of_le_of_lt hle hrt
  refine ⟨hunif, fun θ ↦ Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_⟩
  filter_upwards [self_mem_nhdsWithin, hunif δ hδ] with ε₁ (hε₁ : 0 < ε₁) hθ
  have hnonneg : 0 ≤ anisotropicRefractiveIndex ε₁ ε₂ e₁ e₂ θ := by
    rw [anisotropicRefractiveIndex_apply]; exact Real.sqrt_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hθ θ

/-- Orthonormality of the planar circular polarization basis $\{e_+, e_-\} \subset \mathbb{C}^2$. -/
theorem ePlus2_eMinus2_orthonormal :
    hermitianInner ePlus2 ePlus2 = 1 ∧ hermitianInner eMinus2 eMinus2 = 1 ∧
      hermitianInner ePlus2 eMinus2 = 0 := by
  have h2C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [hermitianInner_apply, Fin.sum_univ_two, ePlus2_zero, ePlus2_one, eMinus2_zero,
      eMinus2_one]
    field_simp [hrt2]; rw [h2C]; ring_nf; rw [Complex.I_sq]; ring

/-- Closed-form refractive index $n(\theta) = \sqrt{2 \varepsilon_1 \varepsilon_2 /
(\varepsilon_1 + \varepsilon_2)}$ for circular eigenvectors $e_1 = e_+, e_2 = e_-$. -/
theorem ePlus2_anisotropicRefractiveIndex_eq (ε₁ ε₂ θ : ℝ) :
    anisotropicRefractiveIndex ε₁ ε₂ ePlus2 eMinus2 θ =
      Real.sqrt ((2 * ε₁ * ε₂) / (ε₁ + ε₂)) := by
  have hn1 : Complex.normSq (hermitianInner ePlus2 (inPlaneCrossEz θ)) = 1 / 2 := by
    have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hinner : hermitianInner ePlus2 (inPlaneCrossEz θ) =
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) := by
      simp [hermitianInner_apply, Fin.sum_univ_two, ePlus2_zero, ePlus2_one, inPlaneCrossEz_zero,
        inPlaneCrossEz_one]
      ring
    rw [hinner, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, zero_mul, sub_zero, mul_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add]
    have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [hsq2]
    linear_combination (1 / 2 : ℝ) * Real.sin_sq_add_cos_sq θ
  have hn2 : Complex.normSq (hermitianInner eMinus2 (inPlaneCrossEz θ)) = 1 / 2 := by
    have hinner : hermitianInner eMinus2 (inPlaneCrossEz θ) =
        (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)) := by
      simp [hermitianInner_apply, Fin.sum_univ_two, eMinus2_zero, eMinus2_one, inPlaneCrossEz_zero,
        inPlaneCrossEz_one]
      ring
    rw [hinner, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, zero_mul, sub_zero, mul_zero, Complex.sub_im, Complex.mul_im, one_mul,
      zero_add, zero_sub]
    have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [hsq2]
    linear_combination (1 / 2 : ℝ) * Real.sin_sq_add_cos_sq θ
  rw [anisotropicRefractiveIndex_apply, hn1, hn2]
  congr 1
  field_simp
  ring

/-- Uniform zero-index limit $n(\theta) \to 0$ as $\varepsilon_1 \to 0^+$ for circular
eigenvectors $e_1 = e_+, e_2 = e_-$ and fixed $\varepsilon_2 > 0$. -/
theorem ePlus2_zero_index_limit {ε₂ : ℝ} (hε₂ : 0 < ε₂) (θ : ℝ) :
    Tendsto (fun ε₁ ↦ anisotropicRefractiveIndex ε₁ ε₂ ePlus2 eMinus2 θ) (𝓝[>] 0) (𝓝 0) := by
  have he : (ePlus2 0 * starRingEnd ℂ (ePlus2 1)).im ≠ 0 := by
    have him : (ePlus2 0 * starRingEnd ℂ (ePlus2 1)).im = -(1 / 2 : ℝ) := by
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [ePlus2_zero, ePlus2_one, map_mul, Complex.conj_I, map_inv₀, Complex.conj_ofReal]
      rw [show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
          Complex.I * ((-((Real.sqrt 2 ^ 2 : ℝ)⁻¹) : ℝ) : ℂ) by push_cast; ring]
      simp [hsq]
    rw [him]; norm_num
  exact (complex_eigenvector_zero_index_uniform he hε₂).2 θ

/-- First complex eigenvector $(2, i)/\sqrt{5}$ from Figure 17(d) caption. -/
noncomputable def captionComplexE1 : Vec2C :=
  ![2 / ((Real.sqrt 5 : ℝ) : ℂ), Complex.I / ((Real.sqrt 5 : ℝ) : ℂ)]

/-- Second complex vector $(1, 2i)/\sqrt{5}$ from Figure 17(d) caption (non-orthogonal). -/
noncomputable def captionComplexE2Orig : Vec2C :=
  ![1 / ((Real.sqrt 5 : ℝ) : ℂ), 2 * Complex.I / ((Real.sqrt 5 : ℝ) : ℂ)]

/-- Repaired Hermitian-orthogonal partner $(1, -2i)/\sqrt{5}$ to `captionComplexE1`. -/
noncomputable def captionComplexE2Orth : Vec2C :=
  ![1 / ((Real.sqrt 5 : ℝ) : ℂ), -2 * Complex.I / ((Real.sqrt 5 : ℝ) : ℂ)]

/-- In the Figure 17(d) caption (line 866), $(2, i)/\sqrt{5}$ and $(1, 2i)/\sqrt{5}$ satisfy
unconjugated dot-orthogonality $e_1 \cdot e_2 = 0$, but fail Hermitian orthogonality with
$\langle e_1 \mid e_2 \rangle = 4/5 \neq 0$. -/
theorem captionComplex_orig_nonorthogonal :
    hermitianInner captionComplexE1 captionComplexE2Orig = (4 / 5 : ℂ) ∧
      hermitianInner captionComplexE1 captionComplexE2Orig ≠ 0 ∧
      captionComplexE1 ⬝ᵥ captionComplexE2Orig = 0 := by
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hrt5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hi : hermitianInner captionComplexE1 captionComplexE2Orig = (4 / 5 : ℂ) := by
    simp only [hermitianInner_apply, Fin.sum_univ_two, captionComplexE1, captionComplexE2Orig,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal]
    field_simp [hrt5]
    rw [h5]
    norm_num [Complex.I_sq]
  have hd : captionComplexE1 ⬝ᵥ captionComplexE2Orig = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, captionComplexE1, captionComplexE2Orig,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hrt5]
    ring_nf; simp [Complex.I_sq]
  exact ⟨hi, by rw [hi]; norm_num, hd⟩

/-- Orthonormality of $(2, i)/\sqrt{5}$ and $(1, -2i)/\sqrt{5}$. -/
theorem captionComplex_orth_orthonormal :
    hermitianInner captionComplexE1 captionComplexE1 = 1 ∧
      hermitianInner captionComplexE2Orth captionComplexE2Orth = 1 ∧
      hermitianInner captionComplexE1 captionComplexE2Orth = 0 := by
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hrt5 : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [hermitianInner_apply, Fin.sum_univ_two, captionComplexE1, captionComplexE2Orth,
      map_ofNat]
    field_simp [hrt5]; rw [h5]; ring_nf; rw [Complex.I_sq]; ring

/-- Uniform zero-index limit $n(\theta) \to 0$ as $\varepsilon_1 \to 0^+$ for the Figure 17(d)
orthonormal complex eigenvectors $(2, i)/\sqrt{5}, (1, -2i)/\sqrt{5}$ at fixed
$\varepsilon_2 > 0$. -/
theorem captionComplex_zero_index_limit {ε₂ : ℝ} (hε₂ : 0 < ε₂) (θ : ℝ) :
    Tendsto (fun ε₁ ↦ anisotropicRefractiveIndex ε₁ ε₂ captionComplexE1 captionComplexE2Orth θ)
      (𝓝[>] 0) (𝓝 0) := by
  have he : (captionComplexE1 0 * starRingEnd ℂ (captionComplexE1 1)).im ≠ 0 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have him : (captionComplexE1 0 * starRingEnd ℂ (captionComplexE1 1)).im = -(2 / 5 : ℝ) := by
      simp only [captionComplexE1, Matrix.cons_val_zero, Matrix.cons_val_one, map_div₀,
        Complex.conj_I, Complex.conj_ofReal]
      rw [show (2 / ((Real.sqrt 5 : ℝ) : ℂ)) * (-Complex.I / ((Real.sqrt 5 : ℝ) : ℂ)) =
          Complex.I * ((-2 / (Real.sqrt 5 ^ 2 : ℝ) : ℝ) : ℂ) by push_cast; ring]
      simp [h5]; ring
    rw [him]; norm_num
  exact (complex_eigenvector_zero_index_uniform he hε₂).2 θ

/-- In-plane rotated wavevector $k \times e_z = (k_y, -k_x) \in \mathbb{C}^2$ for
$k = (k_x, k_y) \in \mathbb{R}^2$. -/
def inPlaneKCovCrossEz (k : Vec2R) : Vec2C := ![(k 1 : ℂ), -(k 0 : ℂ)]

lemma inPlaneKCovCrossEz_def :
    inPlaneKCovCrossEz = fun k : Vec2R ↦ ![(k 1 : ℂ), -(k 0 : ℂ)] := by rfl

@[simp, grind =]
lemma inPlaneKCovCrossEz_apply (k : Vec2R) :
    inPlaneKCovCrossEz k = ![(k 1 : ℂ), -(k 0 : ℂ)] := by rfl

/-- Polar relation $(r n(\theta)) \times e_z = r (n(\theta) \times e_z)$ in $\mathbb{C}^2$. -/
lemma inPlaneKCovCrossEz_smul_inPlaneDir (r θ : ℝ) :
    inPlaneKCovCrossEz (r • inPlaneDir θ) = (r : ℂ) • inPlaneCrossEz θ := by
  ext i
  fin_cases i <;> simp [inPlaneKCovCrossEz_apply, inPlaneDir_zero, inPlaneDir_one,
    inPlaneCrossEz_zero, inPlaneCrossEz_one]

/-- Quadratic form evaluation for `eq:dispersion_k` (line 904):
$(k \times e_z)^\dagger (\varepsilon_1^{-1} e_1 \otimes e_1^\star + \varepsilon_2^{-1} e_2 \otimes
e_2^\star) (k \times e_z) = \varepsilon_1^{-1} |\langle e_1 \mid k \times e_z \rangle|^2 +
\varepsilon_2^{-1} |\langle e_2 \mid k \times e_z \rangle|^2$. -/
theorem dispersion_k_quadratic_eq (ε₁ ε₂ : ℝ) (e₁ e₂ : Vec2C) (k : Vec2R) :
    hermitianInner (inPlaneKCovCrossEz k)
        ((((ε₁ : ℂ)⁻¹) • rankOneOuter2 e₁ + ((ε₂ : ℂ)⁻¹) • rankOneOuter2 e₂) *ᵥ
          inPlaneKCovCrossEz k) =
      ((ε₁⁻¹ * Complex.normSq (hermitianInner e₁ (inPlaneKCovCrossEz k)) +
        ε₂⁻¹ * Complex.normSq (hermitianInner e₂ (inPlaneKCovCrossEz k)) : ℝ) : ℂ) := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, rankOneOuter2_mulVec,
    rankOneOuter2_mulVec, smul_smul, smul_smul]
  simp only [hermitianInner_apply, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.normSq_eq_conj_mul_self]
  ring

/-- Polar scaling of the dispersion-surface quadratic form for $k = r n(\theta)$:
$(k \times e_z)^\dagger \varepsilon_\parallel^{-1} (k \times e_z) =
r^2 (n(\theta) \times e_z)^\dagger \varepsilon_\parallel^{-1} (n(\theta) \times e_z)$. -/
theorem anisotropicIndexInvSq_mul_sq_eq (εInv : Matrix (Fin 2) (Fin 2) ℂ) (r θ : ℝ) :
    hermitianInner (inPlaneKCovCrossEz (r • inPlaneDir θ))
        (εInv *ᵥ inPlaneKCovCrossEz (r • inPlaneDir θ)) =
      (r : ℂ) ^ 2 * anisotropicIndexInvSq εInv θ := by
  rw [inPlaneKCovCrossEz_smul_inPlaneDir, Matrix.mulVec_smul, anisotropicIndexInvSq_apply]
  simp only [hermitianInner_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, map_mul,
    Complex.conj_ofReal]
  ring

/-- Equivalence between `eq:dispersion_k` (line 904) at polar wavevector $k = r n(\theta)$
($r > 0$) and the dispersion surface `eq:dispersion_surface` with refractive index $r / k_0$. -/
theorem dispersion_k_polar_iff_surface {ε₁ ε₂ r θ k₀ : ℝ} (hr : 0 < r) (e₁ e₂ : Vec2C) :
    let εInv : Matrix (Fin 2) (Fin 2) ℂ :=
      ((ε₁ : ℂ)⁻¹) • rankOneOuter2 e₁ + ((ε₂ : ℂ)⁻¹) • rankOneOuter2 e₂
    (ε₁⁻¹ * Complex.normSq (hermitianInner e₁ (inPlaneKCovCrossEz (r • inPlaneDir θ))) +
      ε₂⁻¹ * Complex.normSq (hermitianInner e₂ (inPlaneKCovCrossEz (r • inPlaneDir θ))) =
        k₀ ^ 2) ↔
      anisotropicIndexInvSq εInv θ = ((k₀ / r : ℝ) : ℂ) ^ 2 := by
  dsimp only
  have h1 := dispersion_k_quadratic_eq ε₁ ε₂ e₁ e₂ (r • inPlaneDir θ)
  have h2 := anisotropicIndexInvSq_mul_sq_eq
    (((ε₁ : ℂ)⁻¹) • rankOneOuter2 e₁ + ((ε₂ : ℂ)⁻¹) • rankOneOuter2 e₂) r θ
  have hEq : ((ε₁⁻¹ * Complex.normSq (hermitianInner e₁ (inPlaneKCovCrossEz (r • inPlaneDir θ))) +
      ε₂⁻¹ * Complex.normSq (hermitianInner e₂ (inPlaneKCovCrossEz (r • inPlaneDir θ))) : ℝ) :
      ℂ) = (r : ℂ) ^ 2 * anisotropicIndexInvSq
        (((ε₁ : ℂ)⁻¹) • rankOneOuter2 e₁ + ((ε₂ : ℂ)⁻¹) • rankOneOuter2 e₂) θ := by
    rw [← h1, h2]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  constructor
  · intro h
    have hC : ((k₀ : ℂ) ^ 2) = (r : ℂ) ^ 2 * anisotropicIndexInvSq
        (((ε₁ : ℂ)⁻¹) • rankOneOuter2 e₁ + ((ε₂ : ℂ)⁻¹) • rankOneOuter2 e₂) θ := by
      rw [← Complex.ofReal_pow, ← h, hEq]
    rw [Complex.ofReal_div]
    calc anisotropicIndexInvSq _ θ
        = ((r : ℂ) ^ 2)⁻¹ * ((r : ℂ) ^ 2 * anisotropicIndexInvSq _ θ) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hrC), one_mul]
      _ = ((r : ℂ) ^ 2)⁻¹ * (k₀ : ℂ) ^ 2 := by rw [← hC]
      _ = ((k₀ : ℂ) / (r : ℂ)) ^ 2 := by rw [div_pow, div_eq_inv_mul]
  · intro h
    have hC : ((ε₁⁻¹ * Complex.normSq (hermitianInner e₁ (inPlaneKCovCrossEz (r • inPlaneDir θ))) +
        ε₂⁻¹ * Complex.normSq (hermitianInner e₂ (inPlaneKCovCrossEz (r • inPlaneDir θ))) : ℝ) :
        ℂ) = ((k₀ ^ 2 : ℝ) : ℂ) := by
      rw [hEq, h, Complex.ofReal_div, Complex.ofReal_pow]
      field_simp [hrC]
    exact Complex.ofReal_injective hC

/-- Asymptotic bound (`lines 906-909`): for positive eigenvalues $\varepsilon_1, \varepsilon_2 > 0$
solving `eq:dispersion_k` at fixed $k_0$, $|\langle e_1 \mid k \times e_z \rangle|^2 \le
\varepsilon_1 k_0^2$ and hence $\|\langle e_1 \mid k \times e_z \rangle\| \le
\sqrt{\varepsilon_1} |k_0|$. -/
theorem dispersion_k_zero_index_bound {ε₁ ε₂ k₀ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    {e₁ e₂ : Vec2C} {k : Vec2R}
    (heq : ε₁⁻¹ * Complex.normSq (hermitianInner e₁ (inPlaneKCovCrossEz k)) +
      ε₂⁻¹ * Complex.normSq (hermitianInner e₂ (inPlaneKCovCrossEz k)) = k₀ ^ 2) :
    Complex.normSq (hermitianInner e₁ (inPlaneKCovCrossEz k)) ≤ ε₁ * k₀ ^ 2 ∧
      ‖hermitianInner e₁ (inPlaneKCovCrossEz k)‖ ≤ Real.sqrt ε₁ * |k₀| := by
  have h2 : 0 ≤ ε₂⁻¹ * Complex.normSq (hermitianInner e₂ (inPlaneKCovCrossEz k)) :=
    mul_nonneg (inv_nonneg.mpr hε₂.le) (Complex.normSq_nonneg _)
  have h1 : ε₁⁻¹ * Complex.normSq (hermitianInner e₁ (inPlaneKCovCrossEz k)) ≤ k₀ ^ 2 := by
    linarith
  have hns : Complex.normSq (hermitianInner e₁ (inPlaneKCovCrossEz k)) ≤ ε₁ * k₀ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left h1 hε₁.le
    rwa [← mul_assoc, mul_inv_cancel₀ hε₁.ne', one_mul] at hm
  refine ⟨hns, ?_⟩
  have hsq : ‖hermitianInner e₁ (inPlaneKCovCrossEz k)‖ ^ 2 ≤ ε₁ * k₀ ^ 2 := by
    rwa [← Complex.normSq_eq_norm_sq]
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hε₁.le, Real.sqrt_sq_eq_abs] at hrt
  exact hrt

/-- Limit $\langle e_1 \mid k(\varepsilon_1) \times e_z \rangle \to 0$ (`lines 906-909`) for any
family $k : \mathbb{R} \to \mathbb{R}^2$ satisfying `eq:dispersion_k` with fixed $k_0$ and
$\varepsilon_2 > 0$ as $\varepsilon_1 \to 0^+$. -/
theorem dispersion_k_zero_index_tendsto {ε₂ k₀ : ℝ} (hε₂ : 0 < ε₂) {e₁ e₂ : Vec2C}
    {k : ℝ → Vec2R}
    (hk : ∀ᶠ ε₁ in 𝓝[>] (0 : ℝ),
      ε₁⁻¹ * Complex.normSq (hermitianInner e₁ (inPlaneKCovCrossEz (k ε₁))) +
        ε₂⁻¹ * Complex.normSq (hermitianInner e₂ (inPlaneKCovCrossEz (k ε₁))) = k₀ ^ 2) :
    Tendsto (fun ε₁ ↦ hermitianInner e₁ (inPlaneKCovCrossEz (k ε₁))) (𝓝[>] 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbd : ∀ᶠ ε₁ in 𝓝[>] (0 : ℝ),
      ‖hermitianInner e₁ (inPlaneKCovCrossEz (k ε₁))‖ ≤ Real.sqrt ε₁ * |k₀| := by
    filter_upwards [self_mem_nhdsWithin, hk] with ε₁ (hε₁ : 0 < ε₁) heq
    exact (dispersion_k_zero_index_bound hε₁ hε₂ heq).2
  have hsqrt0 : Tendsto (fun ε₁ : ℝ ↦ Real.sqrt ε₁ * |k₀|) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using h0.mul_const |k₀|
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd hsqrt0

/-- For any real in-plane eigenvector $e_3 = (v_0, v_1, 0) \in \mathbb{R}^3$, the unconjugated
dot product `(eZ3 ⨯₃ e₃) ⬝ᵥ w` agrees with `hermitianInner (eZ3 ⨯₃ e₃) w`. -/
theorem real_eZ3_cross_dot_eq_hermitianInner (v : Vec2R) (w : Vec3C) :
    let e₃ : Vec3C := realToComplexVec ![v 0, v 1, 0]
    (eZ3 ⨯₃ e₃) ⬝ᵥ w = hermitianInner (eZ3 ⨯₃ e₃) w := by
  dsimp only
  simp [dotProduct, hermitianInner_apply, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one,
    eZ3_two, realToComplexVec_apply]

/-- Cyclic triple product identity $e_1 \cdot (k \times e_z) = (e_z \times e_1) \cdot k$. -/
theorem dot_cross_eZ3_eq (e₁ k : Vec3C) :
    e₁ ⬝ᵥ (k ⨯₃ eZ3) = (eZ3 ⨯₃ e₁) ⬝ᵥ k := by
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    eZ3_zero, eZ3_one, eZ3_two]
  ring

/-- Equivalence (`lines 910-911`): $(e_z \times e_+) \cdot \nabla h = 0$ if and only if
$\partial_x h + i \partial_y h = 0$ (`wirtingerDbar h = 0`). -/
theorem eZ3_cross_ePlus3_dot_grad_eq_zero_iff (h : Vec2R → ℂ) (x : Vec2R) :
    (eZ3 ⨯₃ ePlus3) ⬝ᵥ ![coordDeriv 0 h x, coordDeriv 1 h x, 0] = 0 ↔
      wirtingerDbar h x = 0 := by
  have hdot : (eZ3 ⨯₃ ePlus3) ⬝ᵥ ![coordDeriv 0 h x, coordDeriv 1 h x, 0] =
      (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * wirtingerDbar h x := by
    simp [dotProduct, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two, ePlus3_zero,
      ePlus3_one, ePlus3_two, wirtingerDbar_apply]
    ring_nf; rw [Complex.I_sq]; ring
  have hc_ne : -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))
  rw [hdot, mul_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left hc_ne, fun h0 ↦ Or.inr h0⟩

/-- Conjugate-direction equivalence: $(e_z \times e_-) \cdot \nabla h = 0$ if and only if
$\partial_x h - i \partial_y h = 0$ (`wirtingerDz h = 0`). -/
theorem eZ3_cross_eMinus3_dot_grad_eq_zero_iff (h : Vec2R → ℂ) (x : Vec2R) :
    (eZ3 ⨯₃ eMinus3) ⬝ᵥ ![coordDeriv 0 h x, coordDeriv 1 h x, 0] = 0 ↔
      wirtingerDz h x = 0 := by
  have hdot : (eZ3 ⨯₃ eMinus3) ⬝ᵥ ![coordDeriv 0 h x, coordDeriv 1 h x, 0] =
      (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * wirtingerDz h x := by
    simp [dotProduct, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two, eMinus3_zero,
      eMinus3_one, eMinus3_two, wirtingerDz_apply]
    ring_nf; rw [Complex.I_sq]; ring
  have hc_ne : Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))
  rw [hdot, mul_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left hc_ne, fun h0 ↦ Or.inr h0⟩

/-- Adjoint-direction equivalence from `eq:dispersion_k` (line 904):
$\langle e_z \times e_+ \mid \nabla h \rangle = 0$ if and only if
$\partial_x h - i \partial_y h = 0$ (`wirtingerDz h = 0`). -/
theorem hermitianInner_eZ3_cross_ePlus3_dot_grad_eq_zero_iff (h : Vec2R → ℂ) (x : Vec2R) :
    hermitianInner (eZ3 ⨯₃ ePlus3) ![coordDeriv 0 h x, coordDeriv 1 h x, 0] = 0 ↔
      wirtingerDz h x = 0 := by
  have hdot : hermitianInner (eZ3 ⨯₃ ePlus3) ![coordDeriv 0 h x, coordDeriv 1 h x, 0] =
      (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * wirtingerDz h x := by
    simp [hermitianInner_apply, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two,
      ePlus3_zero, ePlus3_one, ePlus3_two, wirtingerDz_apply]
    ring_nf; rw [Complex.I_sq]; ring
  have hc_ne : Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'))
  rw [hdot, mul_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left hc_ne, fun h0 ↦ Or.inr h0⟩

/-- Holomorphic decaying interface mode $\exp(i k (x + i y)) = \exp(i k x - k y)$. -/
noncomputable def holoInterfaceMode (k : ℝ) (x : Vec2R) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)))

lemma holoInterfaceMode_def (k : ℝ) :
    holoInterfaceMode k =
      fun x : Vec2R ↦ Complex.exp (Complex.I * (k : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ))) :=
  by rfl

/-- Anti-holomorphic decaying interface mode $\exp(-i k (x - i y)) = \exp(-i k x - k y)$ from
line 912. -/
noncomputable def antiHoloInterfaceMode (k : ℝ) (x : Vec2R) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)))

lemma antiHoloInterfaceMode_def (k : ℝ) :
    antiHoloInterfaceMode k =
      fun x : Vec2R ↦ Complex.exp (-Complex.I * (k : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ))) :=
  by rfl

private lemma coordDeriv_planeExp (a b : ℂ) (x : Vec2R) :
    let f : Vec2R → ℂ := fun y ↦ Complex.exp (a * (y 0 : ℂ) + b * (y 1 : ℂ))
    coordDeriv 0 f x = a * f x ∧ coordDeriv 1 f x = b * f x := by
  dsimp only
  let L : Vec2R →L[ℝ] ℂ :=
    a • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) +
    b • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))
  have hL : ∀ y : Vec2R, L y = a * (y 0 : ℂ) + b * (y 1 : ℂ) := fun y ↦ by
    simp [L, smul_eq_mul]
  have hfun : (fun y : Vec2R ↦ Complex.exp (a * (y 0 : ℂ) + b * (y 1 : ℂ))) =
      fun y ↦ Complex.exp (L y) := by ext y; rw [hL y]
  have hd : HasFDerivAt (fun y : Vec2R ↦ Complex.exp (a * (y 0 : ℂ) + b * (y 1 : ℂ)))
      ((Complex.exp (a * (x 0 : ℂ) + b * (x 1 : ℂ))) • L) x := by
    rw [hfun]
    refine (((Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ).comp x
      L.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [L, hL, smul_eq_mul, mul_comm]
  constructor
  · rw [coordDeriv_apply, hd.fderiv]; simp [L, smul_eq_mul, stdBasis_apply, mul_comm]
  · rw [coordDeriv_apply, hd.fderiv]; simp [L, smul_eq_mul, stdBasis_apply, mul_comm]

/-- The holomorphic interface mode $\exp(i k (x + i y))$ satisfies `wirtingerDbar = 0` everywhere,
while failing `wirtingerDz = 0` for $k \neq 0$. -/
theorem holoInterfaceMode_wirtingerDbar (k : ℝ) (x : Vec2R) :
    wirtingerDbar (holoInterfaceMode k) x = 0 ∧
      wirtingerDz (holoInterfaceMode k) x = 2 * Complex.I * (k : ℂ) * holoInterfaceMode k x ∧
      (k ≠ 0 → wirtingerDz (holoInterfaceMode k) x ≠ 0) := by
  have heq : holoInterfaceMode k =
      fun y ↦ Complex.exp ((Complex.I * (k : ℂ)) * (y 0 : ℂ) + (-(k : ℂ)) * (y 1 : ℂ)) := by
    ext y; rw [holoInterfaceMode_def]; dsimp only; congr 1
    calc Complex.I * (k : ℂ) * ((y 0 : ℂ) + Complex.I * (y 1 : ℂ))
        = Complex.I * (k : ℂ) * (y 0 : ℂ) + Complex.I ^ 2 * (k : ℂ) * (y 1 : ℂ) := by ring
      _ = Complex.I * (k : ℂ) * (y 0 : ℂ) + (-(k : ℂ)) * (y 1 : ℂ) := by rw [Complex.I_sq]; ring
  obtain ⟨hd0, hd1⟩ := coordDeriv_planeExp (Complex.I * (k : ℂ)) (-(k : ℂ)) x
  rw [← heq] at hd0 hd1
  have hdb : wirtingerDbar (holoInterfaceMode k) x = 0 := by
    rw [wirtingerDbar_apply, hd0, hd1]; ring
  have hdz : wirtingerDz (holoInterfaceMode k) x =
      2 * Complex.I * (k : ℂ) * holoInterfaceMode k x := by
    rw [wirtingerDz_apply, hd0, hd1]; ring
  refine ⟨hdb, hdz, fun hk ↦ ?_⟩
  rw [hdz]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hk)) (Complex.exp_ne_zero _)

/-- Exponential decay $\lVert \exp(i k (x + i y)) \rVert = \exp(-k y) \to 0$ as $y \to +\infty$
for $k > 0$. -/
theorem holoInterfaceMode_decay (k : ℝ) (x : Vec2R) :
    ‖holoInterfaceMode k x‖ = Real.exp (-k * x 1) ∧
      (0 < k → 0 < x 1 → ‖holoInterfaceMode k x‖ < 1) ∧
      (0 < k → ∀ x₀ : ℝ, Tendsto (fun y : ℝ ↦ ‖holoInterfaceMode k ![x₀, y]‖) atTop (𝓝 0)) := by
  have hnorm : ∀ y : Vec2R, ‖holoInterfaceMode k y‖ = Real.exp (-k * y 1) := fun y ↦ by
    rw [holoInterfaceMode_def, Complex.norm_exp]
    congr 1
    have hre : (Complex.I * (k : ℂ) * ((y 0 : ℂ) + Complex.I * (y 1 : ℂ))).re = -k * y 1 := by
      calc (Complex.I * (k : ℂ) * ((y 0 : ℂ) + Complex.I * (y 1 : ℂ))).re
          = (Complex.I * (k : ℂ) * (y 0 : ℂ) + Complex.I ^ 2 * (k : ℂ) * (y 1 : ℂ)).re := by
              congr 1; ring
        _ = (Complex.I * ((k * y 0 : ℝ) : ℂ) + ((-k * y 1 : ℝ) : ℂ)).re := by
              rw [Complex.I_sq]; push_cast; ring_nf
        _ = -k * y 1 := by simp
    exact hre
  refine ⟨hnorm x, fun hk hy ↦ ?_, fun hk x₀ ↦ ?_⟩
  · rw [hnorm x, Real.exp_lt_one_iff]; nlinarith
  · simp_rw [hnorm, Matrix.cons_val_one]
    have hlin : Tendsto (fun y : ℝ ↦ -k * y) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk) tendsto_id
    exact Real.tendsto_exp_atBot.comp hlin

/-- Erratum verification for lines 834 & 912: the mode $\exp(-i k (x - i y))$ satisfies
`wirtingerDz = 0` ($\partial_x h - i \partial_y h = 0$) and decays for $k > 0, y > 0$, whereas
for $k \neq 0$ it fails the $\partial_x h + i \partial_y h = 0$ (`wirtingerDbar`) condition of
line 910, having `wirtingerDbar (antiHoloInterfaceMode k) x = -2 i k \exp(-i k (x - i y)) \neq 0`.
-/
theorem antiHoloInterfaceMode_wirtingerDz_and_dbar_erratum (k : ℝ) (x : Vec2R) :
    wirtingerDz (antiHoloInterfaceMode k) x = 0 ∧
      wirtingerDbar (antiHoloInterfaceMode k) x =
        -2 * Complex.I * (k : ℂ) * antiHoloInterfaceMode k x ∧
      (k ≠ 0 → wirtingerDbar (antiHoloInterfaceMode k) x ≠ 0) ∧
      ‖antiHoloInterfaceMode k x‖ = Real.exp (-k * x 1) := by
  have heq : antiHoloInterfaceMode k =
      fun y ↦ Complex.exp ((-Complex.I * (k : ℂ)) * (y 0 : ℂ) + (-(k : ℂ)) * (y 1 : ℂ)) := by
    ext y; rw [antiHoloInterfaceMode_def]; dsimp only; congr 1
    calc -Complex.I * (k : ℂ) * ((y 0 : ℂ) - Complex.I * (y 1 : ℂ))
        = -Complex.I * (k : ℂ) * (y 0 : ℂ) + Complex.I ^ 2 * (k : ℂ) * (y 1 : ℂ) := by ring
      _ = (-Complex.I * (k : ℂ)) * (y 0 : ℂ) + (-(k : ℂ)) * (y 1 : ℂ) := by
          rw [Complex.I_sq]; ring
  obtain ⟨hd0, hd1⟩ := coordDeriv_planeExp (-Complex.I * (k : ℂ)) (-(k : ℂ)) x
  rw [← heq] at hd0 hd1
  have hdz : wirtingerDz (antiHoloInterfaceMode k) x = 0 := by
    rw [wirtingerDz_apply, hd0, hd1]; ring
  have hdb : wirtingerDbar (antiHoloInterfaceMode k) x =
      -2 * Complex.I * (k : ℂ) * antiHoloInterfaceMode k x := by
    rw [wirtingerDbar_apply, hd0, hd1]; ring
  have hnorm : ‖antiHoloInterfaceMode k x‖ = Real.exp (-k * x 1) := by
    rw [antiHoloInterfaceMode_def, Complex.norm_exp]
    congr 1
    calc (-Complex.I * (k : ℂ) * ((x 0 : ℂ) - Complex.I * (x 1 : ℂ))).re
        = (Complex.I * ((-k * x 0 : ℝ) : ℂ) + ((-k * x 1 : ℝ) : ℂ)).re := by
            congr 1; ring_nf; rw [Complex.I_sq]; push_cast; ring
      _ = -k * x 1 := by simp
  refine ⟨hdz, hdb, fun hk ↦ ?_, hnorm⟩
  rw [hdb]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hk)) (Complex.exp_ne_zero _)

/-- Conjugation discrepancy in lines 908–911 for $e_1 = e_+$: while `holoInterfaceMode k`
solves $(e_z \times e_+) \cdot \nabla h = 0$ ($\partial_x h + i\partial_y h = 0$) and
`antiHoloInterfaceMode k` solves $\langle e_z \times e_+ \mid \nabla h \rangle = 0$
($\partial_x h - i\partial_y h = 0$), the two conditions diverge on `holoInterfaceMode 1` at
$x = 0$. -/
theorem eZ3_cross_ePlus3_dot_vs_conj_mismatch :
    (∀ k : ℝ, ∀ x : Vec2R,
      (eZ3 ⨯₃ ePlus3) ⬝ᵥ ![coordDeriv 0 (holoInterfaceMode k) x,
        coordDeriv 1 (holoInterfaceMode k) x, 0] = 0) ∧
    (∀ k : ℝ, ∀ x : Vec2R,
      hermitianInner (eZ3 ⨯₃ ePlus3) ![coordDeriv 0 (antiHoloInterfaceMode k) x,
        coordDeriv 1 (antiHoloInterfaceMode k) x, 0] = 0) ∧
    (eZ3 ⨯₃ ePlus3) ⬝ᵥ ![coordDeriv 0 (holoInterfaceMode 1) 0,
      coordDeriv 1 (holoInterfaceMode 1) 0, 0] = 0 ∧
    hermitianInner (eZ3 ⨯₃ ePlus3) ![coordDeriv 0 (holoInterfaceMode 1) 0,
      coordDeriv 1 (holoInterfaceMode 1) 0, 0] ≠ 0 := by
  refine ⟨fun k x ↦ ?_, fun k x ↦ ?_, ?_, ?_⟩
  · exact (eZ3_cross_ePlus3_dot_grad_eq_zero_iff (holoInterfaceMode k) x).mpr
      (holoInterfaceMode_wirtingerDbar k x).1
  · exact (hermitianInner_eZ3_cross_ePlus3_dot_grad_eq_zero_iff
      (antiHoloInterfaceMode k) x).mpr (antiHoloInterfaceMode_wirtingerDz_and_dbar_erratum k x).1
  · exact (eZ3_cross_ePlus3_dot_grad_eq_zero_iff (holoInterfaceMode 1) 0).mpr
      (holoInterfaceMode_wirtingerDbar 1 0).1
  · intro h
    exact (holoInterfaceMode_wirtingerDbar 1 0).2.2 one_ne_zero
      ((hermitianInner_eZ3_cross_ePlus3_dot_grad_eq_zero_iff (holoInterfaceMode 1) 0).mp h)

end Papers.arxiv_2202_08643
