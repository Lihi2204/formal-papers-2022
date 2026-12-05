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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Bloch-Sphere Polarization Eigenstates in Anisotropic vs. Gyrotropy-Free Media

Formalization of the polarization-eigenstate example of Section V of S. A. R. Horsley, *Tutorial:
Topology, waves, and the refractive index* (`arXiv:2202.08643v1`), under standard Lean axioms.

## Main declarations

* `maxwellZ_polarization_eigenvalue`, `blochPermittivity_eq_matrix`,
  `isHermitian_blochPermittivity`, `blochPermittivity_mulVec_plus`,
  `blochPermittivity_mulVec_minus`, `blochStates_orthonormal`, `blochPermittivity_gap_pos_iff`,
  `sphericalNormal_antipodal`, `blochPermittivity_antipodal`,
  `abelianBerryConnection_blochStatePlus`, `abelianBerryConnection_blochStateMinus`,
  `abelianBerryCurvature_blochStatePlus`, `abelianBerryCurvature_blochStateMinus`,
  `chernNumber_blochStatePlus`, `chernNumber_blochStateMinus`.
* `realAnisotropicPermittivity`, `realAnisotropicStatePlus`, `realAnisotropicStateMinus`,
  `realAnisotropicPermittivity_eigensystem`, `abelianBerryConnection_realAnisotropic_eq_zero`,
  `abelianBerryCurvature_realAnisotropic_eq_zero`, `chernNumber_realAnisotropic_eq_zero`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section V:
* , , ,
  , ,
  , .
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix Electromagnetism MeasureTheory
open scoped Matrix Topology

private lemma sin_double_half (θ : ℝ) : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
  simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (θ / 2)

private lemma cos_double_half_cos (θ : ℝ) : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
  simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul (θ / 2)

private lemma cos_double_half_sin (θ : ℝ) : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
  have hc := Real.cos_sq_add_sin_sq (θ / 2)
  linarith [cos_double_half_cos θ]

/-- Maxwell $z$-propagation reduction to the two-dimensional polarization eigenvalue problem:
eliminating $H$ from $(k/\omega)(e_z \times E) = \mu_0 H$ and
$(k/\omega)(e_z \times H) = -\varepsilon_0 \varepsilon E$ ($\omega \neq 0$) for an in-plane
electric field ($E_z = 0$) and block-diagonal permittivity yields
$\varepsilon_\parallel E_\parallel = (c k / \omega)^2 E_\parallel$ when
$c^2 \varepsilon_0 \mu_0 = 1$. -/
theorem maxwellZ_polarization_eigenvalue {εpar : Matrix (Fin 2) (Fin 2) ℂ} {εzz : ℂ}
    {k ω c ε₀ μ₀ : ℂ} {E H : Vec3C}
    (hε₀ : ε₀ ≠ 0) (hμ₀ : μ₀ ≠ 0) (hω : ω ≠ 0) (hc : c ^ 2 * ε₀ * μ₀ = 1) (hEz : E 2 = 0)
    (hM1 : (k / ω) • (eZ3 ⨯₃ E) = μ₀ • H)
    (hM2 : (k / ω) • (eZ3 ⨯₃ H) = -ε₀ • (Matrix.of
      ![![εpar 0 0, εpar 0 1, 0], ![εpar 1 0, εpar 1 1, 0], ![0, 0, εzz]] *ᵥ E)) :
    εpar *ᵥ ![E 0, E 1] = ((c * k / ω) ^ 2) • ![E 0, E 1] := by
  have hH : H = (μ₀⁻¹ * (k / ω)) • (eZ3 ⨯₃ E) := by
    simpa [smul_smul, inv_mul_cancel₀ hμ₀] using (congr_arg (fun v : Vec3C ↦ μ₀⁻¹ • v) hM1).symm
  rw [hH] at hM2
  have h0 := congr_fun hM2 0
  have h1 := congr_fun hM2 1
  simp only [Pi.smul_apply, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, eZ3_zero, eZ3_one,
    eZ3_two, hEz, smul_eq_mul, zero_mul, mul_zero, one_mul, sub_zero, zero_sub, add_zero] at h0 h1
  have hc2 : (ε₀ * μ₀)⁻¹ = c ^ 2 := inv_eq_of_mul_eq_one_right (by linear_combination hc)
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, smul_eq_mul]
  · have hm : -ε₀ * (εpar 0 0 * E 0 + εpar 0 1 * E 1) = -(ε₀ * ((c * k / ω) ^ 2 * E 0)) := by
      calc _ = k / ω * -(μ₀⁻¹ * (k / ω) * E 0) := by linear_combination -h0
        _ = -(ε₀ * ((ε₀ * μ₀)⁻¹ * (k / ω) ^ 2 * E 0)) := by field_simp [hε₀, hμ₀, hω]
        _ = _ := by rw [hc2]; ring
    exact mul_left_cancel₀ (neg_ne_zero.mpr hε₀) (by linear_combination hm)
  · have hm : -ε₀ * (εpar 1 0 * E 0 + εpar 1 1 * E 1) = -(ε₀ * ((c * k / ω) ^ 2 * E 1)) := by
      calc _ = k / ω * -(μ₀⁻¹ * (k / ω) * E 1) := by linear_combination -h1
        _ = -(ε₀ * ((ε₀ * μ₀)⁻¹ * (k / ω) ^ 2 * E 1)) := by field_simp [hε₀, hμ₀, hω]
        _ = _ := by rw [hc2]; ring
    exact mul_left_cancel₀ (neg_ne_zero.mpr hε₀) (by linear_combination hm)

private example :
    (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![(1 : ℂ), 0] =
      (((1 : ℂ) * 1 / 1) ^ 2) • ![(1 : ℂ), 0] := by
  have hM1 : ((1 : ℂ) / 1) • (eZ3 ⨯₃ ![(1 : ℂ), 0, 0]) = (1 : ℂ) • ![(0 : ℂ), 1, 0] := by
    ext i; fin_cases i <;>
      simp only [Pi.smul_apply, cross_apply, smul_eq_mul, eZ3_zero, eZ3_one, eZ3_two,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      norm_num
  have hM2 : ((1 : ℂ) / 1) • (eZ3 ⨯₃ ![(0 : ℂ), 1, 0]) =
      -(1 : ℂ) • (Matrix.of
        ![![(1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1, 0],
          ![(1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0, (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1, 0],
          ![0, 0, (1 : ℂ)]] *ᵥ ![(1 : ℂ), 0, 0]) := by
    ext i; fin_cases i <;>
      simp only [Pi.smul_apply, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.one_apply, smul_eq_mul, eZ3_zero, eZ3_one, eZ3_two,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, ↓reduceIte,
        zero_ne_one, one_ne_zero] <;>
      norm_num
  exact maxwellZ_polarization_eigenvalue (εpar := 1) (εzz := 1)
    (k := 1) (ω := 1) (c := 1) (ε₀ := 1) (μ₀ := 1)
    (E := ![1, 0, 0]) (H := ![0, 1, 0])
    one_ne_zero one_ne_zero one_ne_zero (by norm_num) rfl hM1 hM2

/-- Explicit matrix representation of `blochPermittivity V₀ V θ φ` in terms of spherical
angles $(\theta, \phi)$. -/
theorem blochPermittivity_eq_matrix (V₀ V θ φ : ℝ) :
    blochPermittivity V₀ V θ φ =
      Matrix.of ![![(V₀ + V * Real.cos θ : ℂ),
          (V * Real.sin θ : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))],
        ![(V * Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)),
          (V₀ - V * Real.cos θ : ℂ)]] := by
  rw [blochPermittivity_apply, TauCeti.pauli_apply]
  have hexp_pos : Complex.exp (Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hexp_neg : Complex.exp (-Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, sphericalNormal_zero,
      sphericalNormal_one, sphericalNormal_two, ↓reduceIte, zero_ne_one, one_ne_zero,
      Complex.real_smul, smul_eq_mul, hexp_pos, hexp_neg] <;> push_cast <;> ring

/-- The Bloch-sphere in-plane permittivity tensor `blochPermittivity V₀ V θ φ` is Hermitian
(lossless) for all real parameters $(V_0, V, \theta, \phi)$. -/
theorem isHermitian_blochPermittivity (V₀ V θ φ : ℝ) :
    (blochPermittivity V₀ V θ φ).IsHermitian := by
  rw [blochPermittivity_apply]
  have h1 : ((V₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_def,
      Complex.conj_ofReal]
  have h2 : (V • TauCeti.pauli (sphericalNormal θ φ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      (TauCeti.isHermitian_pauli (sphericalNormal θ φ)).eq]
  exact h1.add h2

/-- Upper polarization eigenstate equation:
`blochPermittivity V₀ V θ φ *ᵥ blochStatePlus θ φ = (V₀ + V) • blochStatePlus θ φ`. -/
theorem blochPermittivity_mulVec_plus (V₀ V θ φ : ℝ) :
    blochPermittivity V₀ V θ φ *ᵥ blochStatePlus θ φ =
      ((V₀ + V : ℝ) : ℂ) • blochStatePlus θ φ := by
  rw [blochPermittivity_eq_matrix]
  have hsin := sin_double_half θ
  have hcos1 := cos_double_half_cos θ
  have hcos2 := cos_double_half_sin θ
  have hexp : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, blochStatePlus_zero, blochStatePlus_one,
      Pi.smul_apply, smul_eq_mul]
  · have hp : (V * Real.sin θ : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
        ((Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
        (V * Real.sin θ : ℂ) * (Real.sin (θ / 2) : ℂ) := by
      calc _ = (V * Real.sin θ : ℂ) * (Real.sin (θ / 2) : ℂ) *
            (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
        _ = _ := by rw [hexp, mul_one]
    have hsinC : (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
      exact_mod_cast hsin
    have hcos2C : (Real.cos θ : ℂ) = 1 - 2 * (Real.sin (θ / 2) : ℂ) ^ 2 := by
      exact_mod_cast hcos2
    rw [hp, hsinC, hcos2C, Complex.ofReal_add]; ring
  · have hsinC : (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
      exact_mod_cast hsin
    have hcos1C : (Real.cos θ : ℂ) = 2 * (Real.cos (θ / 2) : ℂ) ^ 2 - 1 := by
      exact_mod_cast hcos1
    rw [hsinC, hcos1C, Complex.ofReal_add]; ring

/-- Lower polarization eigenstate equation:
`blochPermittivity V₀ V θ φ *ᵥ blochStateMinus θ φ = (V₀ - V) • blochStateMinus θ φ`. -/
theorem blochPermittivity_mulVec_minus (V₀ V θ φ : ℝ) :
    blochPermittivity V₀ V θ φ *ᵥ blochStateMinus θ φ =
      ((V₀ - V : ℝ) : ℂ) • blochStateMinus θ φ := by
  rw [blochPermittivity_eq_matrix]
  have hsin := sin_double_half θ
  have hcos1 := cos_double_half_cos θ
  have hcos2 := cos_double_half_sin θ
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  ext i; fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, blochStateMinus_zero, blochStateMinus_one,
      Pi.smul_apply, smul_eq_mul]
  · have hsinC : (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
      exact_mod_cast hsin
    have hcos2C : (Real.cos θ : ℂ) = 1 - 2 * (Real.sin (θ / 2) : ℂ) ^ 2 := by
      exact_mod_cast hcos2
    have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    rw [hsinC, hcos2C, Complex.ofReal_sub]
    linear_combination -(V : ℂ) * (Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
      hcs * 2
  · have hp : (V * Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
        ((Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) =
        (V * Real.sin θ : ℂ) * (Real.sin (θ / 2) : ℂ) := by
      calc _ = (V * Real.sin θ : ℂ) * (Real.sin (θ / 2) : ℂ) *
            (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) := by ring
        _ = _ := by rw [hexp, mul_one]
    have hsinC : (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
      exact_mod_cast hsin
    have hcos1C : (Real.cos θ : ℂ) = 2 * (Real.cos (θ / 2) : ℂ) ^ 2 - 1 := by
      exact_mod_cast hcos1
    have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    rw [hp, hsinC, hcos1C, Complex.ofReal_sub]
    linear_combination (V : ℂ) * (Real.cos (θ / 2) : ℂ) * hcs * 2

/-- Orthonormality of the Bloch-sphere polarization eigenstates $|\psi_\pm(\theta, \phi)\rangle$. -/
theorem blochStates_orthonormal (θ φ : ℝ) :
    hermitianInner (blochStatePlus θ φ) (blochStatePlus θ φ) = 1 ∧
      hermitianInner (blochStateMinus θ φ) (blochStateMinus θ φ) = 1 ∧
      hermitianInner (blochStatePlus θ φ) (blochStateMinus θ φ) = 0 := by
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hcp : starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hcm : starRingEnd ℂ (Complex.exp (-Complex.I * (φ : ℂ))) =
      Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have he1 : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have he2 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [hermitianInner_apply, Fin.sum_univ_two, blochStatePlus_zero, blochStatePlus_one,
      blochStateMinus_zero, blochStateMinus_one, map_mul, map_neg, Complex.conj_ofReal, hcp, hcm]
  · linear_combination hcs + (Real.sin (θ / 2) : ℂ) ^ 2 * he1
  · linear_combination hcs + (Real.sin (θ / 2) : ℂ) ^ 2 * he2
  · ring

/-- Spectral gap and isotropic degeneracy of `blochPermittivity`: the eigenvalue splitting
$|(V_0 + V) - (V_0 - V)| = 2|V|$ is positive if and only if $V \neq 0$, and at $V = 0$ the
permittivity collapses to the angle-independent scalar matrix $V_0 I_2$. -/
theorem blochPermittivity_gap_pos_iff (V₀ V θ φ : ℝ) :
    (0 < |(V₀ + V) - (V₀ - V)| ↔ V ≠ 0) ∧
      blochPermittivity V₀ 0 θ φ = (V₀ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨?_, by simp [blochPermittivity_apply]⟩
  have h : |(V₀ + V) - (V₀ - V)| = 2 * |V| := by
    rw [show (V₀ + V) - (V₀ - V) = 2 * V by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h]
  exact ⟨fun hpos ↦ abs_pos.mp (by linarith), fun hne ↦ by have := abs_pos.mpr hne; linarith⟩

/-- Antipodal map $(\theta, \phi) \mapsto (\pi - \theta, \phi + \pi)$ negates `sphericalNormal`. -/
theorem sphericalNormal_antipodal (θ φ : ℝ) :
    sphericalNormal (Real.pi - θ) (φ + Real.pi) = -sphericalNormal θ φ := by
  ext i; fin_cases i <;>
    simp [sphericalNormal_zero, sphericalNormal_one, sphericalNormal_two, Real.sin_pi_sub,
      Real.cos_pi_sub, Real.cos_add_pi, Real.sin_add_pi]

/-- Antipodal material substitution $(\theta, \phi) \mapsto (\pi - \theta, \phi + \pi)$ swaps the
sign of $V$ in `blochPermittivity`, interchanging the two refractive-index polarizations. -/
theorem blochPermittivity_antipodal (V₀ V θ φ : ℝ) :
    blochPermittivity V₀ V (Real.pi - θ) (φ + Real.pi) = blochPermittivity V₀ (-V) θ φ := by
  simp only [blochPermittivity_apply, sphericalNormal_antipodal, map_neg, smul_neg, neg_smul]

private lemma hasDerivAt_halfCos (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.cos (s / 2) : ℂ)) (-(Real.sin (t / 2) : ℂ) / 2) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := (hasDerivAt_id t).div_const 2
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (t / 2)).comp t hd
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.cos (s / 2) : ℂ))
      ((-Real.sin (t / 2) * (1 / 2) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div]
  norm_num; ring

private lemma hasDerivAt_halfSin (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.sin (s / 2) : ℂ)) ((Real.cos (t / 2) : ℂ) / 2) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := (hasDerivAt_id t).div_const 2
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (t / 2)).comp t hd
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.sin (s / 2) : ℂ))
      ((Real.cos (t / 2) * (1 / 2) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  rw [Complex.ofReal_mul, Complex.ofReal_div]
  norm_num; ring

private lemma hasDerivAt_expMul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (Complex.exp (c * (t : ℂ)) * c) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
    simpa [Complex.ofRealCLM_apply] using h1.const_mul c
  exact (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t hlin

private lemma diffAt_comp_proj {g : ℝ → ℂ} {g' : ℂ} (k : Fin 2) (x : Vec2R)
    (hg : HasDerivAt g g' (x k)) : DifferentiableAt ℝ (fun y : Vec2R ↦ g (y k)) x :=
  (hg.hasFDerivAt.comp x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).hasFDerivAt).differentiableAt

private lemma coordDeriv_blochStatePlus (x : Vec2R) :
    coordDeriv 0 (fun y : Vec2R ↦ blochStatePlus (y 0) (y 1)) x =
      ![-(Real.sin (x 0 / 2) : ℂ) / 2,
        ((Real.cos (x 0 / 2) : ℂ) / 2) * Complex.exp (Complex.I * (x 1 : ℂ))] ∧
    coordDeriv 1 (fun y : Vec2R ↦ blochStatePlus (y 0) (y 1)) x =
      ![0, Complex.I * (Real.sin (x 0 / 2) : ℂ) * Complex.exp (Complex.I * (x 1 : ℂ))] := by
  have hc := hasDerivAt_halfCos (x 0)
  have hs := hasDerivAt_halfSin (x 0)
  have he := hasDerivAt_expMul Complex.I (x 1)
  have hp0 := diffAt_comp_proj 0 x hc
  have hp1 := diffAt_comp_proj 0 x hs
  have hp2 := diffAt_comp_proj 1 x he
  have hdiff : DifferentiableAt ℝ (fun y : Vec2R ↦ blochStatePlus (y 0) (y 1)) x := by
    refine differentiableAt_pi.mpr fun k ↦ ?_; fin_cases k
    · simpa only [Fin.zero_eta, blochStatePlus_zero] using hp0
    · simpa only [Fin.mk_one, blochStatePlus_one] using hp1.fun_mul hp2
  constructor <;> (ext k; rw [← coordDeriv_pi_apply _ hdiff k]; fin_cases k)
  · simp only [blochStatePlus_zero, Fin.zero_eta, Matrix.cons_val_zero]
    rw [coordDeriv_comp_proj 0 0 x hc]; simp
  · simp only [blochStatePlus_one, Fin.mk_one, Matrix.cons_val_one]
    rw [coordDeriv_mul_complex 0 hp1 hp2, coordDeriv_comp_proj 0 0 x hs,
      coordDeriv_comp_proj 0 1 x he]; simp
  · simp only [blochStatePlus_zero, Fin.zero_eta, Matrix.cons_val_zero]
    rw [coordDeriv_comp_proj 1 0 x hc]; simp
  · simp only [blochStatePlus_one, Fin.mk_one, Matrix.cons_val_one]
    rw [coordDeriv_mul_complex 1 hp1 hp2, coordDeriv_comp_proj 1 0 x hs,
      coordDeriv_comp_proj 1 1 x he]; simp; ring

private lemma coordDeriv_blochStateMinus (x : Vec2R) :
    coordDeriv 0 (fun y : Vec2R ↦ blochStateMinus (y 0) (y 1)) x =
      ![((Real.cos (x 0 / 2) : ℂ) / 2) * Complex.exp (-Complex.I * (x 1 : ℂ)),
        (Real.sin (x 0 / 2) : ℂ) / 2] ∧
    coordDeriv 1 (fun y : Vec2R ↦ blochStateMinus (y 0) (y 1)) x =
      ![-Complex.I * (Real.sin (x 0 / 2) : ℂ) * Complex.exp (-Complex.I * (x 1 : ℂ)), 0] := by
  have hc := hasDerivAt_halfCos (x 0)
  have hs := hasDerivAt_halfSin (x 0)
  have he := hasDerivAt_expMul (-Complex.I) (x 1)
  have hp0 := diffAt_comp_proj 0 x hc
  have hp1 := diffAt_comp_proj 0 x hs
  have hp2 := diffAt_comp_proj 1 x he
  have hdiff : DifferentiableAt ℝ (fun y : Vec2R ↦ blochStateMinus (y 0) (y 1)) x := by
    refine differentiableAt_pi.mpr fun k ↦ ?_; fin_cases k
    · simpa only [Fin.zero_eta, blochStateMinus_zero] using hp1.fun_mul hp2
    · simpa only [Fin.mk_one, blochStateMinus_one] using hp0.fun_neg
  constructor <;> (ext k; rw [← coordDeriv_pi_apply _ hdiff k]; fin_cases k)
  · simp only [blochStateMinus_zero, Fin.zero_eta, Matrix.cons_val_zero]
    rw [coordDeriv_mul_complex 0 hp1 hp2, coordDeriv_comp_proj 0 0 x hs,
      coordDeriv_comp_proj 0 1 x he]; simp
  · simp only [blochStateMinus_one, Fin.mk_one, Matrix.cons_val_one]
    rw [coordDeriv_neg, coordDeriv_comp_proj 0 0 x hc]; simp; ring
  · simp only [blochStateMinus_zero, Fin.zero_eta, Matrix.cons_val_zero]
    rw [coordDeriv_mul_complex 1 hp1 hp2, coordDeriv_comp_proj 1 0 x hs,
      coordDeriv_comp_proj 1 1 x he]; simp; ring
  · simp only [blochStateMinus_one, Fin.mk_one, Matrix.cons_val_one]
    rw [coordDeriv_neg, coordDeriv_comp_proj 1 0 x hc]; simp

/-- Berry connection of the upper polarization eigenstate $|\psi_+(\theta, \phi)\rangle$:
$A_{+,0}(\theta, \phi) = 0$ and $A_{+,1}(\theta, \phi) = \sin^2(\theta / 2)$. -/
theorem abelianBerryConnection_blochStatePlus (θ φ : ℝ) :
    abelianBerryConnection (fun y : Vec2R ↦ blochStatePlus (y 0) (y 1)) 0 ![θ, φ] = 0 ∧
      abelianBerryConnection (fun y : Vec2R ↦ blochStatePlus (y 0) (y 1)) 1 ![θ, φ] =
        ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  have hd := coordDeriv_blochStatePlus ![θ, φ]
  have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hexp : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  constructor
  · simp only [abelianBerryConnection_apply, hd.1, hermitianInner_apply, Fin.sum_univ_two,
      blochStatePlus_zero, blochStatePlus_one, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul,
      Complex.conj_ofReal, hconj]
    have hp : (Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
        (((Real.cos (θ / 2) : ℂ) / 2) * Complex.exp (Complex.I * (φ : ℂ))) =
        (Real.sin (θ / 2) : ℂ) * ((Real.cos (θ / 2) : ℂ) / 2) := by
      calc _ = (Real.sin (θ / 2) : ℂ) * ((Real.cos (θ / 2) : ℂ) / 2) *
            (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
        _ = _ := by rw [hexp, mul_one]
    rw [hp]; ring
  · simp only [abelianBerryConnection_apply, hd.2, hermitianInner_apply, Fin.sum_univ_two,
      blochStatePlus_zero, blochStatePlus_one, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul,
      Complex.conj_ofReal, hconj, mul_zero, zero_add]
    have hp : (Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
        (Complex.I * (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
        Complex.I * (Real.sin (θ / 2) : ℂ) ^ 2 := by
      calc _ = Complex.I * (Real.sin (θ / 2) : ℂ) ^ 2 *
            (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) := by ring
        _ = _ := by rw [hexp, mul_one]
    rw [hp, Complex.ofReal_pow]; linear_combination -(Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

/-- Berry connection of the lower polarization eigenstate $|\psi_-(\theta, \phi)\rangle$:
$A_{-,0}(\theta, \phi) = 0$ and $A_{-,1}(\theta, \phi) = -\sin^2(\theta / 2) = -A_{+,1}(\theta,
\phi)$. -/
theorem abelianBerryConnection_blochStateMinus (θ φ : ℝ) :
    abelianBerryConnection (fun y : Vec2R ↦ blochStateMinus (y 0) (y 1)) 0 ![θ, φ] = 0 ∧
      abelianBerryConnection (fun y : Vec2R ↦ blochStateMinus (y 0) (y 1)) 1 ![θ, φ] =
        -((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  have hd := coordDeriv_blochStateMinus ![θ, φ]
  have hconj : starRingEnd ℂ (Complex.exp (-Complex.I * (φ : ℂ))) =
      Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hexp : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  constructor
  · simp only [abelianBerryConnection_apply, hd.1, hermitianInner_apply, Fin.sum_univ_two,
      blochStateMinus_zero, blochStateMinus_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_mul, map_neg, Complex.conj_ofReal, hconj]
    have hp : (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
        (((Real.cos (θ / 2) : ℂ) / 2) * Complex.exp (-Complex.I * (φ : ℂ))) =
        (Real.sin (θ / 2) : ℂ) * ((Real.cos (θ / 2) : ℂ) / 2) := by
      calc _ = (Real.sin (θ / 2) : ℂ) * ((Real.cos (θ / 2) : ℂ) / 2) *
            (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) := by ring
        _ = _ := by rw [hexp, mul_one]
    rw [hp]; ring
  · simp only [abelianBerryConnection_apply, hd.2, hermitianInner_apply, Fin.sum_univ_two,
      blochStateMinus_zero, blochStateMinus_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_mul, map_neg, Complex.conj_ofReal, hconj, mul_zero, add_zero]
    have hp : (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
        (-Complex.I * (Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))) =
        -Complex.I * (Real.sin (θ / 2) : ℂ) ^ 2 := by
      calc _ = -Complex.I * (Real.sin (θ / 2) : ℂ) ^ 2 *
            (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) := by ring
        _ = _ := by rw [hexp, mul_one]
    rw [hp, Complex.ofReal_pow]; linear_combination (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

/-- Berry curvature of the upper polarization eigenstate $|\psi_+(\theta, \phi)\rangle$ equals
$\sin(\theta) / 2$. -/
theorem abelianBerryCurvature_blochStatePlus (θ φ : ℝ) :
    abelianBerryCurvature (fun y : Vec2R ↦ blochStatePlus (y 0) (y 1)) ![θ, φ] =
      ((Real.sin θ / 2 : ℝ) : ℂ) := by
  have hA0 : abelianBerryConnection (fun y : Vec2R ↦ blochStatePlus (y 0) (y 1)) 0 = fun _ ↦ 0 :=
    funext fun y ↦ by
      rw [show y = ![y 0, y 1] by ext k; fin_cases k <;> rfl]
      exact (abelianBerryConnection_blochStatePlus (y 0) (y 1)).1
  have hA1 : abelianBerryConnection (fun y : Vec2R ↦ blochStatePlus (y 0) (y 1)) 1 =
      fun y ↦ ((Real.sin (y 0 / 2) ^ 2 : ℝ) : ℂ) :=
    funext fun y ↦ by
      rw [show y = ![y 0, y 1] by ext k; fin_cases k <;> rfl]
      exact (abelianBerryConnection_blochStatePlus (y 0) (y 1)).2
  rw [abelianBerryCurvature_apply, hA0, hA1, coordDeriv_const, sub_zero]
  have hd_sin : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (θ / 2)).comp θ ((hasDerivAt_id θ).div_const 2)
  have hd_real : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2) ^ 2) (Real.sin θ / 2) θ := by
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2) ^ 2)
        (2 * Real.sin (θ / 2) ^ (2 - 1) * (Real.cos (θ / 2) * (1 / 2))) θ := by
      simpa [Pi.pow_def] using hd_sin.pow 2
    refine h2.congr_deriv ?_
    have hsin := sin_double_half θ; simp [pow_one]; linarith
  have hdc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hd_real
  have hf : (fun y : Vec2R ↦ ((Real.sin (y 0 / 2) ^ 2 : ℝ) : ℂ)) =
      fun y ↦ (Complex.ofRealCLM ∘ fun t : ℝ ↦ Real.sin (t / 2) ^ 2) (y 0) := rfl
  rw [hf, coordDeriv_comp_proj 0 0 ![θ, φ] hdc]; simp

/-- Berry curvature of the lower polarization eigenstate $|\psi_-(\theta, \phi)\rangle$ equals
$-\sin(\theta) / 2$. -/
theorem abelianBerryCurvature_blochStateMinus (θ φ : ℝ) :
    abelianBerryCurvature (fun y : Vec2R ↦ blochStateMinus (y 0) (y 1)) ![θ, φ] =
      -((Real.sin θ / 2 : ℝ) : ℂ) := by
  have hA0 : abelianBerryConnection (fun y : Vec2R ↦ blochStateMinus (y 0) (y 1)) 0 =
      fun _ ↦ 0 := funext fun y ↦ by
    rw [show y = ![y 0, y 1] by ext k; fin_cases k <;> rfl]
    exact (abelianBerryConnection_blochStateMinus (y 0) (y 1)).1
  have hA1 : abelianBerryConnection (fun y : Vec2R ↦ blochStateMinus (y 0) (y 1)) 1 =
      fun y ↦ -abelianBerryConnection (fun z : Vec2R ↦ blochStatePlus (z 0) (z 1)) 1 y :=
    funext fun y ↦ by
      rw [show y = ![y 0, y 1] by ext k; fin_cases k <;> rfl,
        (abelianBerryConnection_blochStateMinus (y 0) (y 1)).2,
        (abelianBerryConnection_blochStatePlus (y 0) (y 1)).2]
  have hA0p : abelianBerryConnection (fun y : Vec2R ↦ blochStatePlus (y 0) (y 1)) 0 =
      fun _ ↦ 0 := funext fun y ↦ by
    rw [show y = ![y 0, y 1] by ext k; fin_cases k <;> rfl]
    exact (abelianBerryConnection_blochStatePlus (y 0) (y 1)).1
  rw [abelianBerryCurvature_apply, hA0, hA1, coordDeriv_const, coordDeriv_neg, sub_zero]
  have hp := abelianBerryCurvature_blochStatePlus θ φ
  rw [abelianBerryCurvature_apply, hA0p, coordDeriv_const, sub_zero] at hp; rw [hp]

/-- First Chern number of the upper Bloch-sphere polarization eigenstate $|\psi_+\rangle$:
$\mathrm{Ch}_+ = \frac{1}{2\pi} \int_0^{2\pi} d\phi \int_0^\pi d\theta\,\Omega_+(\theta,\phi)
= 1$. -/
theorem chernNumber_blochStatePlus :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ in (0 : ℝ)..Real.pi,
          abelianBerryCurvature (fun y : Vec2R ↦ blochStatePlus (y 0) (y 1)) ![θ, φ] = 1 := by
  simp_rw [abelianBerryCurvature_blochStatePlus, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_div, integral_sin, Real.cos_zero, Real.cos_pi]
  norm_num [intervalIntegral.integral_const]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]

/-- First Chern number of the lower Bloch-sphere polarization eigenstate $|\psi_-\rangle$:
$\mathrm{Ch}_- = \frac{1}{2\pi} \int_0^{2\pi} d\phi \int_0^\pi d\theta\,\Omega_-(\theta,\phi)
= -1$. -/
theorem chernNumber_blochStateMinus :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ in (0 : ℝ)..Real.pi,
          abelianBerryCurvature (fun y : Vec2R ↦ blochStateMinus (y 0) (y 1)) ![θ, φ] = -1 := by
  simp_rw [abelianBerryCurvature_blochStateMinus, intervalIntegral.integral_neg]
  rw [mul_neg, ← chernNumber_blochStatePlus]
  simp_rw [abelianBerryCurvature_blochStatePlus]

/-- Gyrotropy-free real symmetric in-plane permittivity family
$\begin{pmatrix} V_0\cos\phi + V\cos\theta & V\sin\theta \\ V\sin\theta & V_0\cos\phi - V\cos\theta
\end{pmatrix}$. -/
noncomputable def realAnisotropicPermittivity (V₀ V θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(V₀ * Real.cos φ + V * Real.cos θ : ℂ), (V * Real.sin θ : ℂ)],
    ![(V * Real.sin θ : ℂ), (V₀ * Real.cos φ - V * Real.cos θ : ℂ)]]

/-- Unapplied expansion of `realAnisotropicPermittivity`. -/
lemma realAnisotropicPermittivity_def :
    realAnisotropicPermittivity = fun V₀ V θ φ : ℝ ↦
      Matrix.of ![![(V₀ * Real.cos φ + V * Real.cos θ : ℂ), (V * Real.sin θ : ℂ)],
        ![(V * Real.sin θ : ℂ), (V₀ * Real.cos φ - V * Real.cos θ : ℂ)]] := by rfl

/-- Evaluation of `realAnisotropicPermittivity`. -/
@[simp, grind =]
lemma realAnisotropicPermittivity_apply (V₀ V θ φ : ℝ) :
    realAnisotropicPermittivity V₀ V θ φ =
      Matrix.of ![![(V₀ * Real.cos φ + V * Real.cos θ : ℂ), (V * Real.sin θ : ℂ)],
        ![(V * Real.sin θ : ℂ), (V₀ * Real.cos φ - V * Real.cos θ : ℂ)]] := by rfl

/-- Upper real linear-polarization eigenstate $(\cos(\theta/2), \sin(\theta/2))^T$ of the
gyrotropy-free permittivity family. -/
noncomputable def realAnisotropicStatePlus (θ : ℝ) : Vec2C :=
  ![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ)]

/-- Unapplied expansion of `realAnisotropicStatePlus`. -/
lemma realAnisotropicStatePlus_def :
    realAnisotropicStatePlus = fun θ : ℝ ↦ ![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ)] := by
  rfl

/-- Evaluation of `realAnisotropicStatePlus` at index 0. -/
@[simp]
lemma realAnisotropicStatePlus_zero (θ : ℝ) :
    realAnisotropicStatePlus θ 0 = (Real.cos (θ / 2) : ℂ) := by rfl

/-- Evaluation of `realAnisotropicStatePlus` at index 1. -/
@[simp]
lemma realAnisotropicStatePlus_one (θ : ℝ) :
    realAnisotropicStatePlus θ 1 = (Real.sin (θ / 2) : ℂ) := by rfl

/-- Lower real linear-polarization eigenstate $(\sin(\theta/2), -\cos(\theta/2))^T$ of the
gyrotropy-free permittivity family. -/
noncomputable def realAnisotropicStateMinus (θ : ℝ) : Vec2C :=
  ![(Real.sin (θ / 2) : ℂ), -(Real.cos (θ / 2) : ℂ)]

/-- Unapplied expansion of `realAnisotropicStateMinus`. -/
lemma realAnisotropicStateMinus_def :
    realAnisotropicStateMinus = fun θ : ℝ ↦
      ![(Real.sin (θ / 2) : ℂ), -(Real.cos (θ / 2) : ℂ)] := by rfl

/-- Evaluation of `realAnisotropicStateMinus` at index 0. -/
@[simp]
lemma realAnisotropicStateMinus_zero (θ : ℝ) :
    realAnisotropicStateMinus θ 0 = (Real.sin (θ / 2) : ℂ) := by rfl

/-- Evaluation of `realAnisotropicStateMinus` at index 1. -/
@[simp]
lemma realAnisotropicStateMinus_one (θ : ℝ) :
    realAnisotropicStateMinus θ 1 = -(Real.cos (θ / 2) : ℂ) := by rfl

/-- Full eigensystem and orthonormality of the gyrotropy-free permittivity family
`realAnisotropicPermittivity V₀ V θ φ`, with eigenvalues $V_0 \cos\phi \pm V$ and
$\phi$-independent real eigenstates. -/
theorem realAnisotropicPermittivity_eigensystem (V₀ V θ φ : ℝ) :
    realAnisotropicPermittivity V₀ V θ φ *ᵥ realAnisotropicStatePlus θ =
        ((V₀ * Real.cos φ + V : ℝ) : ℂ) • realAnisotropicStatePlus θ ∧
      realAnisotropicPermittivity V₀ V θ φ *ᵥ realAnisotropicStateMinus θ =
        ((V₀ * Real.cos φ - V : ℝ) : ℂ) • realAnisotropicStateMinus θ ∧
      hermitianInner (realAnisotropicStatePlus θ) (realAnisotropicStatePlus θ) = 1 ∧
      hermitianInner (realAnisotropicStateMinus θ) (realAnisotropicStateMinus θ) = 1 ∧
      hermitianInner (realAnisotropicStatePlus θ) (realAnisotropicStateMinus θ) = 0 := by
  have hsin := sin_double_half θ
  have hcos1 := cos_double_half_cos θ
  have hcos2 := cos_double_half_sin θ
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp only [realAnisotropicPermittivity_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
        realAnisotropicStatePlus_zero, realAnisotropicStatePlus_one, Pi.smul_apply, smul_eq_mul]
    · rw [hsin, hcos2]; push_cast; ring
    · rw [hsin, hcos1]; push_cast; ring
  · ext i; fin_cases i <;>
      simp only [realAnisotropicPermittivity_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
        realAnisotropicStateMinus_zero, realAnisotropicStateMinus_one, Pi.smul_apply, smul_eq_mul]
    · rw [hsin, hcos1]; push_cast; ring
    · rw [hsin, hcos2]; push_cast; ring
  · simp only [hermitianInner_apply, Fin.sum_univ_two, realAnisotropicStatePlus_zero,
      realAnisotropicStatePlus_one, Complex.conj_ofReal]
    linear_combination hcs
  · simp only [hermitianInner_apply, Fin.sum_univ_two, realAnisotropicStateMinus_zero,
      realAnisotropicStateMinus_one, map_neg, Complex.conj_ofReal]
    linear_combination hcs
  · simp only [hermitianInner_apply, Fin.sum_univ_two, realAnisotropicStatePlus_zero,
      realAnisotropicStatePlus_one, realAnisotropicStateMinus_zero, realAnisotropicStateMinus_one,
      Complex.conj_ofReal]; ring

/-- Both Berry connections vanish identically for the gyrotropy-free real eigenstates
`realAnisotropicStatePlus` and `realAnisotropicStateMinus`. -/
theorem abelianBerryConnection_realAnisotropic_eq_zero (j : Fin 2) (x : Vec2R) :
    abelianBerryConnection (fun y : Vec2R ↦ realAnisotropicStatePlus (y 0)) j x = 0 ∧
      abelianBerryConnection (fun y : Vec2R ↦ realAnisotropicStateMinus (y 0)) j x = 0 := by
  have hc := hasDerivAt_halfCos (x 0)
  have hs := hasDerivAt_halfSin (x 0)
  have hp0 := diffAt_comp_proj 0 x hc
  have hp1 := diffAt_comp_proj 0 x hs
  have hdp : DifferentiableAt ℝ (fun y : Vec2R ↦ realAnisotropicStatePlus (y 0)) x := by
    rw [differentiableAt_pi]; intro k; fin_cases k
    · exact hp0
    · exact hp1
  have hdm : DifferentiableAt ℝ (fun y : Vec2R ↦ realAnisotropicStateMinus (y 0)) x := by
    rw [differentiableAt_pi]; intro k; fin_cases k
    · exact hp1
    · exact hp0.neg
  constructor
  · simp only [abelianBerryConnection_apply, hermitianInner_apply, Fin.sum_univ_two,
      ← coordDeriv_pi_apply j hdp, realAnisotropicStatePlus_zero, realAnisotropicStatePlus_one,
      Complex.conj_ofReal]
    rw [coordDeriv_comp_proj j 0 x hc, coordDeriv_comp_proj j 0 x hs]
    split_ifs <;> push_cast <;> ring
  · simp only [abelianBerryConnection_apply, hermitianInner_apply, Fin.sum_univ_two,
      ← coordDeriv_pi_apply j hdm, realAnisotropicStateMinus_zero, realAnisotropicStateMinus_one,
      map_neg, Complex.conj_ofReal]
    rw [coordDeriv_comp_proj j 0 x hs, coordDeriv_neg, coordDeriv_comp_proj j 0 x hc]
    split_ifs <;> push_cast <;> ring

/-- Both Berry curvatures vanish identically for the gyrotropy-free real eigenstates. -/
theorem abelianBerryCurvature_realAnisotropic_eq_zero (x : Vec2R) :
    abelianBerryCurvature (fun y : Vec2R ↦ realAnisotropicStatePlus (y 0)) x = 0 ∧
      abelianBerryCurvature (fun y : Vec2R ↦ realAnisotropicStateMinus (y 0)) x = 0 := by
  have hp : ∀ j : Fin 2,
      abelianBerryConnection (fun y : Vec2R ↦ realAnisotropicStatePlus (y 0)) j = fun _ ↦ 0 :=
    fun j ↦ funext fun y ↦ (abelianBerryConnection_realAnisotropic_eq_zero j y).1
  have hm : ∀ j : Fin 2,
      abelianBerryConnection (fun y : Vec2R ↦ realAnisotropicStateMinus (y 0)) j = fun _ ↦ 0 :=
    fun j ↦ funext fun y ↦ (abelianBerryConnection_realAnisotropic_eq_zero j y).2
  constructor <;> simp [abelianBerryCurvature_apply, hp, hm]

/-- Both first Chern numbers vanish ($\mathrm{Ch}_+ = \mathrm{Ch}_- = 0$) for the gyrotropy-free
real anisotropic permittivity family. -/
theorem chernNumber_realAnisotropic_eq_zero :
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ in (0 : ℝ)..Real.pi,
            abelianBerryCurvature (fun y : Vec2R ↦ realAnisotropicStatePlus (y 0)) ![θ, φ] = 0) ∧
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ∫ θ in (0 : ℝ)..Real.pi,
            abelianBerryCurvature (fun y : Vec2R ↦ realAnisotropicStateMinus (y 0)) ![θ, φ] =
        0) := by
  constructor
  · simp_rw [(abelianBerryCurvature_realAnisotropic_eq_zero _).1]; simp
  · simp_rw [(abelianBerryCurvature_realAnisotropic_eq_zero _).2]; simp

end Papers.arxiv_2202_08643
