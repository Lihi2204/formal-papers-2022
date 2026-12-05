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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import Papers.arxiv_2202_08643.CoordCalculus
import Papers.arxiv_2202_08643.SurfaceCurvature

/-!
# Abelian Berry Connection, Spin-1 Twist Operator, Parallel Transport, and Dipole Nodes

Formalization of Section 4 (`The Berry connection and the Euler characteristic`) together with
the real/abelian covariant-derivative and parallel-transport section of Appendix A of
S. A. R. Horsley, *Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`),
under standard Lean axioms.

## Main declarations

* Complex tangent state and spin-$1$ operator: `hermitianInner_complexTangentState_self`,
  `abelianBerryConnection_complexTangentState`, `spinOneCrossOp_isHermitian`,
  `spinOneCrossOp_mulVec`, `spinOneCrossOp_eigenstate_plus`, `spinOneCrossOp_eigenstate_minus`,
  `spinOneCrossOp_eigenstate_zero`, `complexTangentFrame_orthonormal`,
  `complexTangentFrame_completeness`, `berryCurvature_eq_spinOneCrossOp_twist`,
  `complexTangentState_rotate`, `hasDerivAt_complexTangentState_rotate`.
* Abelian parallel transport and curvature form (Appendix A): `surface_vector_change`,
  `surface_covariant_derivative_matrix`, `surface_complex_line_bundle_connection`,
  `surface_parallel_transport_iff`, `abelianCurvatureForm`, `abelianCurvatureForm_antisymm`,
  `abelianCurvatureForm_contract_eps2`, `parallelTransport_phase_deriv`,
  `parallelTransport_phase_integral`, `abelianLoop_rect_greens`, `abelianLoop_square_limit`,
  `abelianLoop_orientation_sign_counterexample`.
* Electric dipole polarization, nodal index $+1$, and angular spectrum transversality:
  `dipoleTransverseProj`, `dipolePolarization`, `dipoleTransverseProj_dot_radial`,
  `dipoleTransverseProj_dot_self`, `dipoleTransverseProj_eq_zero_iff`,
  `dipolePolarization_dot_self`, `dipolePolarization_ez_spherical`,
  `dipolePolarization_northPole_index`, `dipolePolarization_southPole_index`,
  `angularDecomposition_integrand_transverse_helmholtz`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`):
* Section 4 (, lines 229–290): ,
  , , ,
  , ,
  .
* Appendix A (lines 1232–1260): ,
  , ,
  , , ,
  .

## Formalization Notes

In Appendix A ( and , lines 1250 and 1254), the
counterclockwise boundary integral $\oint_{\partial R} A \cdot \mathrm{d}x$ equals
$\iint_R (\partial_0 A_1 - \partial_1 A_0) = -\iint_R (\Omega_{01} - \Omega_{10})$ by Stokes'
theorem (`abelianLoop_rect_greens`, `abelianLoop_square_limit`), whereas lines 1250 and 1254
print $\partial_2 A_1 - \partial_1 A_2 = \Omega_{ij} \varepsilon_{ij}$ with the opposite sign;
`abelianLoop_orientation_sign_counterexample` exhibits $A(x, y) = (0, x)$ on $[0, 1]^2$, where
$\oint A \cdot \mathrm{d}x = +1$ and $\iint (\partial_y A_x - \partial_x A_y) = -1$.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Electromagnetism Filter Matrix MeasureTheory Topology
open scoped ContDiff Matrix Real Topology

private lemma coordDeriv_unit_dot_zero {e : Vec2R → Vec3R} {x : Vec2R}
    (he : DifferentiableAt ℝ e x) (hunit : ∀ᶠ y in 𝓝 x, e y ⬝ᵥ e y = 1) (j : Fin 2) :
    e x ⬝ᵥ coordDeriv j e x = 0 := by
  have h0 : coordDeriv j (fun y ↦ e y ⬝ᵥ e y) x = 0 := by
    rw [coordDeriv_congr_nhds j hunit, coordDeriv_apply]; simp
  rw [coordDeriv_dotProduct3 j he he, dotProduct_comm (coordDeriv j e x) (e x)] at h0; linarith

/-- For unit real vectors $(e_1, e_2)$ in $\mathbb{R}^3$, the complex tangent state
$|\psi\rangle = \frac{1}{\sqrt{2}}(e_1 + i e_2)$ has unit Hermitian norm. -/
theorem hermitianInner_complexTangentState_self {e₁ e₂ : Vec3R}
    (h11 : e₁ ⬝ᵥ e₁ = 1) (h22 : e₂ ⬝ᵥ e₂ = 1) :
    hermitianInner (complexTangentState e₁ e₂) (complexTangentState e₁ e₂) = 1 := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  simp only [hermitianInner_apply, Fin.sum_univ_three, complexTangentState_apply, map_mul,
    map_inv₀, map_add, Complex.conj_ofReal, Complex.conj_I]
  field_simp [hs2]
  have hdot1 : (e₁ 0 : ℂ) ^ 2 + (e₁ 1 : ℂ) ^ 2 + (e₁ 2 : ℂ) ^ 2 = 1 := by
    simpa [sq] using dot_eq_C h11
  have hdot2 : (e₂ 0 : ℂ) ^ 2 + (e₂ 1 : ℂ) ^ 2 + (e₂ 2 : ℂ) ^ 2 = 1 := by
    simpa [sq] using dot_eq_C h22
  rw [hsq2]; ring_nf; rw [Complex.I_sq]; linear_combination hdot1 + hdot2

private lemma coordDeriv_complexTangentState {e₁ e₂ : Vec2R → Vec3R} {x : Vec2R}
    (he₁ : DifferentiableAt ℝ e₁ x) (he₂ : DifferentiableAt ℝ e₂ x) (j : Fin 2) :
    coordDeriv j (fun y ↦ complexTangentState (e₁ y) (e₂ y)) x =
      complexTangentState (coordDeriv j e₁ x) (coordDeriv j e₂ x) := by
  have h1 : DifferentiableAt ℝ (fun y ↦ realToComplexVec (e₁ y)) x :=
    differentiableAt_pi.mpr fun k ↦ differentiableAt_ofReal ((differentiableAt_pi.mp he₁) k)
  have h2 : DifferentiableAt ℝ (fun y ↦ realToComplexVec (e₂ y)) x :=
    differentiableAt_pi.mpr fun k ↦ differentiableAt_ofReal ((differentiableAt_pi.mp he₂) k)
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have h1c : DifferentiableAt ℝ (fun y ↦ c • realToComplexVec (e₁ y)) x := h1.const_smul c
  have h2c : DifferentiableAt ℝ (fun y ↦ (c * Complex.I) • realToComplexVec (e₂ y)) x :=
    h2.const_smul (c * Complex.I)
  have hfun : (fun y ↦ complexTangentState (e₁ y) (e₂ y)) =
      fun y ↦ c • realToComplexVec (e₁ y) + (c * Complex.I) • realToComplexVec (e₂ y) := by
    ext y k; simp [complexTangentState_apply, c]; ring
  rw [hfun, coordDeriv_add j h1c h2c, coordDeriv_const_smul_C j c h1,
    coordDeriv_const_smul_C j (c * Complex.I) h2, coordDeriv_realToComplexVec j he₁,
    coordDeriv_realToComplexVec j he₂]
  ext k; simp [complexTangentState_apply, c]; ring

/-- The abelian Berry connection of the complex tangent state
$|\psi(x)\rangle = \frac{1}{\sqrt{2}}(e_1(x) + i e_2(x))$ equals the surface spin connection
$A_j(x) = e_1(x) \cdot \partial_j e_2(x)$. -/
theorem abelianBerryConnection_complexTangentState {e₁ e₂ : Vec2R → Vec3R} {x : Vec2R}
    (he₁ : DifferentiableAt ℝ e₁ x) (he₂ : DifferentiableAt ℝ e₂ x)
    (h11 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₁ y = 1) (h22 : ∀ᶠ y in 𝓝 x, e₂ y ⬝ᵥ e₂ y = 1)
    (h12 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₂ y = 0) (j : Fin 2) :
    abelianBerryConnection (fun y ↦ complexTangentState (e₁ y) (e₂ y)) j x =
      (surfaceSpinConnection e₁ e₂ j x : ℂ) := by
  have hd11C := dot_eq_C (coordDeriv_unit_dot_zero he₁ h11 j)
  have hd22C := dot_eq_C (coordDeriv_unit_dot_zero he₂ h22 j)
  have hanti : e₂ x ⬝ᵥ coordDeriv j e₁ x = -(e₁ x ⬝ᵥ coordDeriv j e₂ x) := by
    have h := surfaceSpinConnection_eq_neg_dot_coordDeriv he₁ he₂ h12 j
    rw [surfaceSpinConnection_apply] at h; linarith
  have hantiC := dot_eq_C hanti
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [abelianBerryConnection_apply, coordDeriv_complexTangentState he₁ he₂ j,
    surfaceSpinConnection_apply]
  simp only [hermitianInner_apply, dotProduct, Fin.sum_univ_three, complexTangentState_apply,
    map_mul, map_inv₀, map_add, Complex.conj_ofReal, Complex.conj_I, ofReal_add, ofReal_mul]
  field_simp [hs2]
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  simp only [ofReal_neg, ofReal_zero, dotProduct, Fin.sum_univ_three, ofReal_add,
    ofReal_mul] at hd11C hd22C hantiC
  rw [hsq2]; ring_nf; rw [Complex.I_sq, hI3]; ring_nf
  linear_combination -Complex.I * hd11C - Complex.I * hd22C - hantiC

/-- The spin-$1$ cross-product operator $\hat{L}(v) = i (v \times \cdot)$ is Hermitian for every
real vector $v \in \mathbb{R}^3$. -/
theorem spinOneCrossOp_isHermitian (v : Vec3R) : (spinOneCrossOp v).IsHermitian := by
  rw [Matrix.IsHermitian, spinOneCrossOp_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.conj_I]

/-- Action of the spin-$1$ operator $\hat{L}(v)$ on any vector $u \in \mathbb{C}^3$:
$\hat{L}(v) u = i (v \times u)$. -/
theorem spinOneCrossOp_mulVec (v : Vec3R) (u : Vec3C) :
    spinOneCrossOp v *ᵥ u = Complex.I • (realToComplexVec v ⨯₃ u) := by
  rw [spinOneCrossOp_def]
  ext k; fin_cases k <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, cross_apply, realToComplexVec_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] <;> ring

/-- For an orthonormal pair $(e_1, e_2)$, the complex tangent state $|\psi\rangle$ is an
eigenstate of $\hat{L}(e_1 \times e_2)$ with eigenvalue $+1$. -/
theorem spinOneCrossOp_eigenstate_plus {e₁ e₂ : Vec3R}
    (h11 : e₁ ⬝ᵥ e₁ = 1) (h22 : e₂ ⬝ᵥ e₂ = 1) (h12 : e₁ ⬝ᵥ e₂ = 0) :
    spinOneCrossOp (e₁ ⨯₃ e₂) *ᵥ complexTangentState e₁ e₂ = complexTangentState e₁ e₂ := by
  rw [spinOneCrossOp_mulVec, complexTangentState_def]; dsimp only
  rw [map_smul, map_add, map_smul, ← realToComplexVec_crossProduct,
    ← realToComplexVec_crossProduct, frame_cross_n_e1 h11 h12, frame_cross_n_e2 h22 h12,
    realToComplexVec_neg]
  ext k; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

/-- For an orthonormal pair $(e_1, e_2)$, the conjugate complex tangent state
$|\phi\rangle = \frac{1}{\sqrt{2}}(e_1 - i e_2)$ is an eigenstate of $\hat{L}(e_1 \times e_2)$
with eigenvalue $-1$. -/
theorem spinOneCrossOp_eigenstate_minus {e₁ e₂ : Vec3R}
    (h11 : e₁ ⬝ᵥ e₁ = 1) (h22 : e₂ ⬝ᵥ e₂ = 1) (h12 : e₁ ⬝ᵥ e₂ = 0) :
    spinOneCrossOp (e₁ ⨯₃ e₂) *ᵥ complexTangentState e₁ (-e₂) = -complexTangentState e₁ (-e₂) := by
  rw [spinOneCrossOp_mulVec, complexTangentState_def]; dsimp only
  rw [realToComplexVec_neg, map_smul, map_add, map_smul, map_neg, ← realToComplexVec_crossProduct,
    ← realToComplexVec_crossProduct, frame_cross_n_e1 h11 h12, frame_cross_n_e2 h22 h12,
    realToComplexVec_neg]
  ext k; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

/-- The surface normal $|\chi\rangle = n = e_1 \times e_2$ is a zero eigenstate of
$\hat{L}(n)$. -/
theorem spinOneCrossOp_eigenstate_zero (n : Vec3R) :
    spinOneCrossOp n *ᵥ realToComplexVec n = 0 := by
  rw [spinOneCrossOp_mulVec, cross_self, smul_zero]

/-- The three eigenstates $|\psi\rangle, |\phi\rangle, |\chi\rangle$ of
$\hat{L}(e_1 \times e_2)$ form an orthonormal triple in $\mathbb{C}^3$. -/
theorem complexTangentFrame_orthonormal {e₁ e₂ : Vec3R}
    (h11 : e₁ ⬝ᵥ e₁ = 1) (h22 : e₂ ⬝ᵥ e₂ = 1) (h12 : e₁ ⬝ᵥ e₂ = 0) :
    let ψ := complexTangentState e₁ e₂
    let φ := complexTangentState e₁ (-e₂)
    let χ := realToComplexVec (e₁ ⨯₃ e₂)
    hermitianInner ψ ψ = 1 ∧ hermitianInner φ φ = 1 ∧ hermitianInner χ χ = 1 ∧
      hermitianInner ψ φ = 0 ∧ hermitianInner ψ χ = 0 ∧ hermitianInner φ χ = 0 := by
  intro ψ φ χ
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  refine ⟨hermitianInner_complexTangentState_self h11 h22,
    hermitianInner_complexTangentState_self h11 (by simpa using h22), ?_, ?_, ?_, ?_⟩
  · simp only [χ, hermitianInner_apply, realToComplexVec_apply, Complex.conj_ofReal]
    exact_mod_cast frame_cross_dot_self h11 h22 h12
  · simp only [ψ, φ, hermitianInner_apply, Fin.sum_univ_three, complexTangentState_apply,
      Pi.neg_apply, map_mul, map_inv₀, map_add, Complex.conj_ofReal, Complex.conj_I, ofReal_neg]
    field_simp [hs2]
    have hdot1 : (e₁ 0 : ℂ) ^ 2 + (e₁ 1 : ℂ) ^ 2 + (e₁ 2 : ℂ) ^ 2 = 1 := by
      simpa [sq] using dot_eq_C h11
    have hdot2 : (e₂ 0 : ℂ) ^ 2 + (e₂ 1 : ℂ) ^ 2 + (e₂ 2 : ℂ) ^ 2 = 1 := by
      simpa [sq] using dot_eq_C h22
    have hdot12 := dot_eq_C h12
    simp only [Complex.ofReal_zero] at hdot12
    ring_nf; rw [Complex.I_sq]; ring_nf
    linear_combination hdot1 - hdot2 - 2 * Complex.I * hdot12
  · have hdsc := dot_eq_C (dot_self_cross e₁ e₂)
    have hdcs := dot_eq_C (dot_cross_self e₁ e₂)
    simp only [Complex.ofReal_zero] at hdsc hdcs
    simp only [ψ, χ, hermitianInner_apply, Fin.sum_univ_three, complexTangentState_apply,
      realToComplexVec_apply, map_mul, map_inv₀, map_add, Complex.conj_ofReal, Complex.conj_I]
    linear_combination ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (hdsc - Complex.I * hdcs)
  · have hdsc := dot_eq_C (dot_self_cross e₁ e₂)
    have hdcs := dot_eq_C (dot_cross_self e₁ e₂)
    simp only [Complex.ofReal_zero] at hdsc hdcs
    simp only [φ, χ, hermitianInner_apply, Fin.sum_univ_three, complexTangentState_apply,
      Pi.neg_apply, realToComplexVec_apply, map_mul, map_inv₀, map_add, map_neg,
      Complex.conj_ofReal, Complex.conj_I, ofReal_neg]
    linear_combination ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (hdsc + Complex.I * hdcs)

/-- Completeness relation $|\psi\rangle\langle\psi| + |\phi\rangle\langle\phi| +
|\chi\rangle\langle\chi| = I_3$ of the spin-$1$ eigenbasis on $\mathbb{C}^3$. -/
theorem complexTangentFrame_completeness {e₁ e₂ : Vec3R}
    (h11 : e₁ ⬝ᵥ e₁ = 1) (h22 : e₂ ⬝ᵥ e₂ = 1) (h12 : e₁ ⬝ᵥ e₂ = 0) (u : Vec3C) :
    let ψ := complexTangentState e₁ e₂
    let φ := complexTangentState e₁ (-e₂)
    let χ := realToComplexVec (e₁ ⨯₃ e₂)
    hermitianInner ψ u • ψ + hermitianInner φ u • φ + hermitianInner χ u • χ = u := by
  intro ψ φ χ
  let Q : Mat3R := Matrix.of ![e₁, e₂, e₁ ⨯₃ e₂]
  have hu : realToComplexMat Qᵀ *ᵥ (realToComplexMat Q *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, ← realToComplexMat_mul,
      frame_orth_matrix_transpose_mul h11 h22 h12, realToComplexMat_one, Matrix.one_mulVec]
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  ext k; rw [← congr_fun hu k]
  simp only [ψ, φ, χ, hermitianInner_apply, complexTangentState_apply, realToComplexVec_apply,
    Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Fin.sum_univ_three, map_mul, map_inv₀,
    map_add, map_neg, Complex.conj_ofReal, Complex.conj_I, ofReal_neg, Matrix.mulVec, dotProduct,
    realToComplexMat_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.cons_val]
  field_simp [hs2]; rw [hsq2]; ring_nf; rw [Complex.I_sq]; ring

private lemma matCoordDeriv_spinOneCrossOp {n : Vec2R → Vec3R} {x : Vec2R}
    (hn : DifferentiableAt ℝ n x) (j : Fin 2) :
    matCoordDeriv j (fun y ↦ spinOneCrossOp (n y)) x = spinOneCrossOp (coordDeriv j n x) := by
  have hn' := differentiableAt_pi.mp hn
  have hIc (a : ℂ) (k : Fin 3) :
      coordDeriv j (fun y ↦ a * (n y k : ℂ)) x = a * (coordDeriv j n x k : ℂ) := by
    have h1 := coordDeriv_const_smul_C j a (differentiableAt_ofReal (hn' k))
    simp only [smul_eq_mul] at h1
    rw [h1, coordDeriv_ofReal j (hn' k), ← coordDeriv_pi_apply j hn k]
  ext a b; rw [matCoordDeriv_apply, spinOneCrossOp_def]
  fin_cases a <;> fin_cases b <;>
    simp only [spinOneCrossOp_def, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val]
  · simp [coordDeriv_apply]
  · exact hIc (-Complex.I) 2
  · exact hIc Complex.I 1
  · exact hIc Complex.I 2
  · simp [coordDeriv_apply]
  · exact hIc (-Complex.I) 0
  · exact hIc (-Complex.I) 1
  · exact hIc Complex.I 0
  · simp [coordDeriv_apply]

/-- Full operator-twist Berry-curvature chain: the abelian Berry curvature of $|\psi\rangle$
equals the $|\chi\rangle$-projected derivative commutator, equals the $\partial_j \hat{L}$
operator-twist commutator, and equals the solid-angle Gaussian curvature density
$n \cdot (\partial_0 n \times \partial_1 n)$. -/
theorem berryCurvature_eq_spinOneCrossOp_twist {e₁ e₂ : Vec2R → Vec3R} {x : Vec2R}
    (he₁ : ContDiffAt ℝ 2 e₁ x) (he₂ : ContDiffAt ℝ 2 e₂ x)
    (h11 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₁ y = 1) (h22 : ∀ᶠ y in 𝓝 x, e₂ y ⬝ᵥ e₂ y = 1)
    (h12 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₂ y = 0) :
    let n : Vec2R → Vec3R := fun y ↦ e₁ y ⨯₃ e₂ y
    let ψ : Vec2R → Vec3C := fun y ↦ complexTangentState (e₁ y) (e₂ y)
    let χ : Vec2R → Vec3C := fun y ↦ realToComplexVec (n y)
    let L : Vec2R → Mat3C := fun y ↦ spinOneCrossOp (n y)
    abelianBerryCurvature ψ x =
        -Complex.I * (hermitianInner (coordDeriv 0 ψ x) (χ x) *
          hermitianInner (χ x) (coordDeriv 1 ψ x) -
          hermitianInner (coordDeriv 1 ψ x) (χ x) *
            hermitianInner (χ x) (coordDeriv 0 ψ x)) ∧
      -Complex.I * (hermitianInner (coordDeriv 0 ψ x) (χ x) *
          hermitianInner (χ x) (coordDeriv 1 ψ x) -
          hermitianInner (coordDeriv 1 ψ x) (χ x) *
            hermitianInner (χ x) (coordDeriv 0 ψ x)) =
        -Complex.I * (hermitianInner (ψ x) (matCoordDeriv 0 L x *ᵥ χ x) *
          hermitianInner (χ x) (matCoordDeriv 1 L x *ᵥ ψ x) -
          hermitianInner (ψ x) (matCoordDeriv 1 L x *ᵥ χ x) *
            hermitianInner (χ x) (matCoordDeriv 0 L x *ᵥ ψ x)) ∧
      -Complex.I * (hermitianInner (ψ x) (matCoordDeriv 0 L x *ᵥ χ x) *
          hermitianInner (χ x) (matCoordDeriv 1 L x *ᵥ ψ x) -
          hermitianInner (ψ x) (matCoordDeriv 1 L x *ᵥ χ x) *
            hermitianInner (χ x) (matCoordDeriv 0 L x *ᵥ ψ x)) =
        (solidAngleDensity n x : ℂ) := by
  intro n ψ χ L
  have hd1 := he₁.differentiableAt two_ne_zero; have hd2 := he₂.differentiableAt two_ne_zero
  have h11x := h11.self_of_nhds; have h22x := h22.self_of_nhds; have h12x := h12.self_of_nhds
  have hdn_diff : DifferentiableAt ℝ n x :=
    differentiableAt_pi.mpr fun k ↦ by
      have h1' := differentiableAt_pi.mp hd1; have h2' := differentiableAt_pi.mp hd2
      fin_cases k
      · exact ((h1' 1).mul (h2' 2)).sub ((h1' 2).mul (h2' 1))
      · exact ((h1' 2).mul (h2' 0)).sub ((h1' 0).mul (h2' 2))
      · exact ((h1' 0).mul (h2' 1)).sub ((h1' 1).mul (h2' 0))
  have hA_eq (j : Fin 2) : abelianBerryConnection ψ j =ᶠ[𝓝 x]
      fun y ↦ (surfaceSpinConnection e₁ e₂ j y : ℂ) := by
    filter_upwards [(he₁.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero,
      (he₂.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero,
      h11.eventually_nhds, h22.eventually_nhds, h12.eventually_nhds] with y hy1 hy2 hy11 hy22 hy12
    exact abelianBerryConnection_complexTangentState hy1 hy2 hy11 hy22 hy12 j
  have hA_diff (j : Fin 2) : DifferentiableAt ℝ (surfaceSpinConnection e₁ e₂ j) x := by
    have h1' := differentiableAt_pi.mp hd1
    have h2' := differentiableAt_pi.mp (differentiableAt_coordDeriv_of_contDiffAt j he₂)
    have hfun : surfaceSpinConnection e₁ e₂ j =
        fun y ↦ (e₁ y 0 * coordDeriv j e₂ y 0 + e₁ y 1 * coordDeriv j e₂ y 1) +
          e₁ y 2 * coordDeriv j e₂ y 2 := by
      ext y; simp [surfaceSpinConnection_apply, dotProduct, Fin.sum_univ_three]
    rw [hfun]; exact (((h1' 0).mul (h2' 0)).add ((h1' 1).mul (h2' 1))).add ((h1' 2).mul (h2' 2))
  have hcurv_eq : abelianBerryCurvature ψ x = (solidAngleDensity n x : ℂ) := by
    rw [abelianBerryCurvature_apply, coordDeriv_congr_nhds 0 (hA_eq 1),
      coordDeriv_congr_nhds 1 (hA_eq 0), coordDeriv_ofReal 0 (hA_diff 1),
      coordDeriv_ofReal 1 (hA_diff 0), ← Complex.ofReal_sub,
      ← solidAngleDensity_cross_eq_spinConnection_curl hd1 he₂ h11 h22 h12]
  have hbra_ket (j : Fin 2) : hermitianInner (coordDeriv j ψ x) (χ x) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((n x ⬝ᵥ coordDeriv j e₁ x : ℝ) : ℂ) -
        Complex.I * ((n x ⬝ᵥ coordDeriv j e₂ x : ℝ) : ℂ)) := by
    rw [coordDeriv_complexTangentState hd1 hd2 j]
    simp only [χ, hermitianInner_apply, dotProduct, Fin.sum_univ_three, complexTangentState_apply,
      realToComplexVec_apply, map_mul, map_inv₀, map_add, Complex.conj_ofReal, Complex.conj_I,
      ofReal_add, ofReal_mul]; ring
  have hket_bra (j : Fin 2) : hermitianInner (χ x) (coordDeriv j ψ x) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((n x ⬝ᵥ coordDeriv j e₁ x : ℝ) : ℂ) +
        Complex.I * ((n x ⬝ᵥ coordDeriv j e₂ x : ℝ) : ℂ)) := by
    rw [coordDeriv_complexTangentState hd1 hd2 j]
    simp only [χ, hermitianInner_apply, dotProduct, Fin.sum_univ_three, complexTangentState_apply,
      realToComplexVec_apply, Complex.conj_ofReal, ofReal_add, ofReal_mul]; ring
  have hop_left (j : Fin 2) :
      hermitianInner (ψ x) (matCoordDeriv j L x *ᵥ χ x) =
        hermitianInner (coordDeriv j ψ x) (χ x) := by
    rw [matCoordDeriv_spinOneCrossOp hdn_diff j, spinOneCrossOp_mulVec,
      coordDeriv_frame_normal hd1 hd2 h11 h22 h12 j, ← realToComplexVec_crossProduct]
    have hcr : (-((e₁ x ⨯₃ e₂ x) ⬝ᵥ coordDeriv j e₁ x) • e₁ x -
        ((e₁ x ⨯₃ e₂ x) ⬝ᵥ coordDeriv j e₂ x) • e₂ x) ⨯₃ n x =
        (n x ⬝ᵥ coordDeriv j e₁ x) • e₂ x - (n x ⬝ᵥ coordDeriv j e₂ x) • e₁ x := by
      have he1n : e₁ x ⨯₃ n x = -e₂ x := by
        rw [← neg_eq_iff_eq_neg, cross_anticomm]; exact frame_cross_n_e1 h11x h12x
      have he2n : e₂ x ⨯₃ n x = e₁ x := by
        rw [← cross_anticomm (n x) (e₂ x), frame_cross_n_e2 h22x h12x, neg_neg]
      simp only [sub_eq_add_neg, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
        map_smul, LinearMap.smul_apply, he1n, he2n, smul_neg, neg_neg, neg_smul]; rfl
    rw [hcr, hbra_ket j]
    simp only [ψ, hermitianInner_apply, Fin.sum_univ_three, complexTangentState_apply,
      Pi.smul_apply, realToComplexVec_apply, Pi.sub_apply, smul_eq_mul, map_mul, map_inv₀, map_add,
      Complex.conj_ofReal, Complex.conj_I, ofReal_sub, ofReal_mul]
    have hdot11 := dot_eq_C h11x; have hdot22 := dot_eq_C h22x; have hdot12 := dot_eq_C h12x
    simp only [Complex.ofReal_one, Complex.ofReal_zero] at hdot11 hdot22 hdot12
    ring_nf; rw [Complex.I_sq]; ring_nf
    linear_combination ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      (((n x ⬝ᵥ coordDeriv j e₁ x : ℝ) : ℂ) * (hdot22 + Complex.I * hdot12) +
        ((n x ⬝ᵥ coordDeriv j e₂ x : ℝ) : ℂ) * (-Complex.I * hdot11 - hdot12))
  have hop_right (j : Fin 2) :
      hermitianInner (χ x) (matCoordDeriv j L x *ᵥ ψ x) =
        hermitianInner (χ x) (coordDeriv j ψ x) := by
    have hH : (matCoordDeriv j L x).IsHermitian := by
      rw [matCoordDeriv_spinOneCrossOp hdn_diff j]; exact spinOneCrossOp_isHermitian _
    rw [hermitianInner_hermitian_mulVec hH, ← hermitianInner_conj_symm (ψ x)
      (matCoordDeriv j L x *ᵥ χ x)]
    have hl := hop_left j
    simp only [L, χ, ψ] at hl ⊢
    rw [hl, hbra_ket j, hket_bra j]
    simp only [map_mul, map_inv₀, map_sub, Complex.conj_ofReal, Complex.conj_I]; ring
  have hmid : -Complex.I * (hermitianInner (coordDeriv 0 ψ x) (χ x) *
      hermitianInner (χ x) (coordDeriv 1 ψ x) -
      hermitianInner (coordDeriv 1 ψ x) (χ x) * hermitianInner (χ x) (coordDeriv 0 ψ x)) =
      (solidAngleDensity n x : ℂ) := by
    rw [hbra_ket 0, hket_bra 1, hbra_ket 1, hket_bra 0,
      solidAngleDensity_cross_eq_normal_proj hd1 hd2 h11 h22 h12]
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
    push_cast; field_simp [hs2]; rw [hsq2]; ring_nf; rw [Complex.I_sq]; ring
  refine ⟨hcurv_eq.trans hmid.symm, ?_, ?_⟩
  · rw [hop_left 0, hop_right 1, hop_left 1, hop_right 0]
  · rw [hop_left 0, hop_right 1, hop_left 1, hop_right 0, hmid]

/-- Rotating an orthonormal frame $(e_1, e_2)$ in the tangent plane by angle $\theta$ multiplies
the complex tangent state $|\psi\rangle$ by the phase factor $e^{i\theta}$. -/
theorem complexTangentState_rotate (e₁ e₂ : Vec3R) (θ : ℝ) :
    complexTangentState (Real.cos θ • e₁ - Real.sin θ • e₂)
        (Real.sin θ • e₁ + Real.cos θ • e₂) =
      Complex.exp (Complex.I * (θ : ℂ)) • complexTangentState e₁ e₂ := by
  ext k; rw [Pi.smul_apply, smul_eq_mul, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  simp only [complexTangentState_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ofReal_sub, ofReal_add, ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin]
  ring_nf; rw [Complex.I_sq]; ring

/-- Infinitesimal phase-shift identity at $\theta = 0$: rotating $(e_1, e_2)$ at unit angular speed
yields $\langle\psi \mid \frac{d}{d\theta}\big|_{\theta=0} |\psi(\theta)\rangle\rangle = i$. -/
theorem hasDerivAt_complexTangentState_rotate {e₁ e₂ : Vec3R}
    (h11 : e₁ ⬝ᵥ e₁ = 1) (h22 : e₂ ⬝ᵥ e₂ = 1) :
    HasDerivAt
      (fun θ : ℝ ↦ complexTangentState (Real.cos θ • e₁ - Real.sin θ • e₂)
        (Real.sin θ • e₁ + Real.cos θ • e₂))
      (Complex.I • complexTangentState e₁ e₂) 0 ∧
      hermitianInner (complexTangentState e₁ e₂) (Complex.I • complexTangentState e₁ e₂) =
        Complex.I := by
  refine ⟨?_, ?_⟩
  · have hfun : (fun θ : ℝ ↦ complexTangentState (Real.cos θ • e₁ - Real.sin θ • e₂)
        (Real.sin θ • e₁ + Real.cos θ • e₂)) =
        fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)) • complexTangentState e₁ e₂ :=
      funext (complexTangentState_rotate e₁ e₂)
    rw [hfun]
    have hlin : HasDerivAt (fun θ : ℝ ↦ Complex.I * (θ : ℂ)) Complex.I 0 := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
      simpa using h1.const_mul Complex.I
    have hexp : HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) Complex.I 0 := by
      have hce : HasDerivAt (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)))
          (Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) * Complex.I) 0 :=
        (Complex.hasDerivAt_exp (Complex.I * ((0 : ℝ) : ℂ))).comp (0 : ℝ) hlin
      exact hce.congr_deriv (by simp)
    have hsc := hexp.smul_const (complexTangentState e₁ e₂)
    exact hsc
  · have hsmul : hermitianInner (complexTangentState e₁ e₂)
        (Complex.I • complexTangentState e₁ e₂) =
        Complex.I * hermitianInner (complexTangentState e₁ e₂) (complexTangentState e₁ e₂) := by
      simp only [hermitianInner_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul, hermitianInner_complexTangentState_self h11 h22, mul_one]

/-! #### Appendix A: Abelian Covariant Derivative and Parallel Transport -/

/-- Leibniz expansion of a tangent vector field $V = V_1 e_1 + V_2 e_2$ along coordinate $x_j$. -/
theorem surface_vector_change {e₁ e₂ : Vec2R → Vec3R} {V₁ V₂ : Vec2R → ℝ} {x : Vec2R}
    (he₁ : DifferentiableAt ℝ e₁ x) (he₂ : DifferentiableAt ℝ e₂ x)
    (hV₁ : DifferentiableAt ℝ V₁ x) (hV₂ : DifferentiableAt ℝ V₂ x) (j : Fin 2) :
    coordDeriv j (fun y ↦ V₁ y • e₁ y + V₂ y • e₂ y) x =
      (coordDeriv j V₁ x • e₁ x + V₁ x • coordDeriv j e₁ x) +
        (coordDeriv j V₂ x • e₂ x + V₂ x • coordDeriv j e₂ x) := by
  rw [coordDeriv_add j (hV₁.fun_smul he₁) (hV₂.fun_smul he₂), coordDeriv_smul j hV₁ he₁,
    coordDeriv_smul j hV₂ he₂]

/-- Matrix form of the surface covariant derivative of a tangent vector field
$V = V_1 e_1 + V_2 e_2$ in an orthonormal tangent frame $(e_1, e_2)$:
$(e_1 \cdot \partial_j V, e_2 \cdot \partial_j V) = \partial_j (V_1, V_2) +
A_j \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} (V_1, V_2)$. -/
theorem surface_covariant_derivative_matrix {e₁ e₂ : Vec2R → Vec3R} {V₁ V₂ : Vec2R → ℝ} {x : Vec2R}
    (he₁ : DifferentiableAt ℝ e₁ x) (he₂ : DifferentiableAt ℝ e₂ x)
    (hV₁ : DifferentiableAt ℝ V₁ x) (hV₂ : DifferentiableAt ℝ V₂ x)
    (h11 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₁ y = 1) (h22 : ∀ᶠ y in 𝓝 x, e₂ y ⬝ᵥ e₂ y = 1)
    (h12 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₂ y = 0) (j : Fin 2) :
    let V : Vec2R → Vec3R := fun y ↦ V₁ y • e₁ y + V₂ y • e₂ y
    ![e₁ x ⬝ᵥ coordDeriv j V x, e₂ x ⬝ᵥ coordDeriv j V x] =
      ![coordDeriv j V₁ x, coordDeriv j V₂ x] +
        surfaceSpinConnection e₁ e₂ j x •
          (Matrix.of ![![(0 : ℝ), 1], ![-1, 0]] *ᵥ ![V₁ x, V₂ x]) := by
  intro V
  have h11x := h11.self_of_nhds; have h22x := h22.self_of_nhds; have h12x := h12.self_of_nhds
  have h21x : e₂ x ⬝ᵥ e₁ x = 0 := (dotProduct_comm _ _).trans h12x
  have hd11 := coordDeriv_unit_dot_zero he₁ h11 j
  have hd22 := coordDeriv_unit_dot_zero he₂ h22 j
  have hanti := surfaceSpinConnection_eq_neg_dot_coordDeriv he₁ he₂ h12 j
  have hV : coordDeriv j V x =
      (coordDeriv j V₁ x • e₁ x + V₁ x • coordDeriv j e₁ x) +
        (coordDeriv j V₂ x • e₂ x + V₂ x • coordDeriv j e₂ x) :=
    surface_vector_change he₁ he₂ hV₁ hV₂ j
  ext k; fin_cases k
  · have hlhs : e₁ x ⬝ᵥ coordDeriv j V x =
        coordDeriv j V₁ x + surfaceSpinConnection e₁ e₂ j x * V₂ x := by
      rw [hV, dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        h11x, hd11, h12x, surfaceSpinConnection_apply]; ring
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one]
    exact hlhs.trans (by ring)
  · have hlhs : e₂ x ⬝ᵥ coordDeriv j V x =
        coordDeriv j V₂ x - surfaceSpinConnection e₁ e₂ j x * V₁ x := by
      rw [hV, dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        h21x, hanti, h22x, hd22]; ring
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    exact hlhs.trans (by ring)

/-- Complex line-bundle form of the surface covariant derivative:
$(e_1 + i e_2) \cdot \partial_j V = \partial_j(V_1 + i V_2) - i A_j (V_1 + i V_2)$. -/
theorem surface_complex_line_bundle_connection {e₁ e₂ : Vec2R → Vec3R} {V₁ V₂ : Vec2R → ℝ}
    {x : Vec2R} (he₁ : DifferentiableAt ℝ e₁ x) (he₂ : DifferentiableAt ℝ e₂ x)
    (hV₁ : DifferentiableAt ℝ V₁ x) (hV₂ : DifferentiableAt ℝ V₂ x)
    (h11 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₁ y = 1) (h22 : ∀ᶠ y in 𝓝 x, e₂ y ⬝ᵥ e₂ y = 1)
    (h12 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₂ y = 0) (j : Fin 2) :
    let V : Vec2R → Vec3R := fun y ↦ V₁ y • e₁ y + V₂ y • e₂ y
    (realToComplexVec (e₁ x) + Complex.I • realToComplexVec (e₂ x)) ⬝ᵥ
        realToComplexVec (coordDeriv j V x) =
      coordDeriv j (fun y ↦ (V₁ y : ℂ) + Complex.I * (V₂ y : ℂ)) x -
        Complex.I * (surfaceSpinConnection e₁ e₂ j x : ℂ) *
          ((V₁ x : ℂ) + Complex.I * (V₂ x : ℂ)) := by
  intro V
  have hmat := surface_covariant_derivative_matrix he₁ he₂ hV₁ hV₂ h11 h22 h12 j
  have hr0 : e₁ x ⬝ᵥ coordDeriv j V x =
      coordDeriv j V₁ x + surfaceSpinConnection e₁ e₂ j x * V₂ x := by
    have h := congr_fun hmat 0
    simp only [Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one] at h
    exact h.trans (by ring)
  have hr1 : e₂ x ⬝ᵥ coordDeriv j V x =
      coordDeriv j V₂ x - surfaceSpinConnection e₁ e₂ j x * V₁ x := by
    have h := congr_fun hmat 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply] at h
    exact h.trans (by ring)
  have hV1C := differentiableAt_ofReal hV₁; have hV2C := differentiableAt_ofReal hV₂
  have hIV2 : coordDeriv j (fun y ↦ Complex.I * (V₂ y : ℂ)) x =
      Complex.I * Complex.ofReal (coordDeriv j V₂ x) := by
    have h1 := coordDeriv_const_smul_C j Complex.I hV2C
    simp only [smul_eq_mul] at h1; rw [h1, coordDeriv_ofReal j hV₂]
  rw [coordDeriv_add j hV1C (hV2C.const_mul Complex.I), coordDeriv_ofReal j hV₁, hIV2,
    add_dotProduct, smul_dotProduct, smul_eq_mul, realToComplexVec_dotProduct,
    realToComplexVec_dotProduct, hr0, hr1]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Equivalence between vanishing tangential covariant derivative (parallel transport of
$V = V_1 e_1 + V_2 e_2$) and the complex line-bundle parallel-transport equation
$\partial_j (V_1 + i V_2) - i A_j (V_1 + i V_2) = 0$. -/
theorem surface_parallel_transport_iff {e₁ e₂ : Vec2R → Vec3R} {V₁ V₂ : Vec2R → ℝ} {x : Vec2R}
    (he₁ : DifferentiableAt ℝ e₁ x) (he₂ : DifferentiableAt ℝ e₂ x)
    (hV₁ : DifferentiableAt ℝ V₁ x) (hV₂ : DifferentiableAt ℝ V₂ x)
    (h11 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₁ y = 1) (h22 : ∀ᶠ y in 𝓝 x, e₂ y ⬝ᵥ e₂ y = 1)
    (h12 : ∀ᶠ y in 𝓝 x, e₁ y ⬝ᵥ e₂ y = 0) (j : Fin 2) :
    let V : Vec2R → Vec3R := fun y ↦ V₁ y • e₁ y + V₂ y • e₂ y
    (e₁ x ⬝ᵥ coordDeriv j V x = 0 ∧ e₂ x ⬝ᵥ coordDeriv j V x = 0) ↔
      coordDeriv j (fun y ↦ (V₁ y : ℂ) + Complex.I * (V₂ y : ℂ)) x -
        Complex.I * (surfaceSpinConnection e₁ e₂ j x : ℂ) *
          ((V₁ x : ℂ) + Complex.I * (V₂ x : ℂ)) = 0 := by
  intro V
  rw [← surface_complex_line_bundle_connection he₁ he₂ hV₁ hV₂ h11 h22 h12 j,
    add_dotProduct, smul_dotProduct, smul_eq_mul, realToComplexVec_dotProduct,
    realToComplexVec_dotProduct]
  constructor
  · rintro ⟨h0, h1⟩; rw [h0, h1]; simp
  · intro h
    have hre := congr_arg Complex.re h; have him := congr_arg Complex.im h
    simp only [add_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, sub_zero,
      add_zero, zero_re, add_im, mul_im, zero_add, zero_im] at hre him
    exact ⟨hre, him⟩

/-- Abelian curvature $2$-form
$\Omega_{ij}(x) = \frac{1}{2}(\partial_j A_i(x) - \partial_i A_j(x))$
from Appendix A (, line 1258). -/
noncomputable def abelianCurvatureForm {d : ℕ} (A : Fin d → (Fin d → ℝ) → ℝ)
    (i j : Fin d) (x : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (coordDeriv j (A i) x - coordDeriv i (A j) x)

lemma abelianCurvatureForm_def {d : ℕ} (A : Fin d → (Fin d → ℝ) → ℝ) (i j : Fin d) :
    abelianCurvatureForm A i j =
      fun x ↦ (1 / 2 : ℝ) * (coordDeriv j (A i) x - coordDeriv i (A j) x) := by rfl

@[simp, grind =]
lemma abelianCurvatureForm_apply {d : ℕ} (A : Fin d → (Fin d → ℝ) → ℝ)
    (i j : Fin d) (x : Fin d → ℝ) :
    abelianCurvatureForm A i j x =
      (1 / 2 : ℝ) * (coordDeriv j (A i) x - coordDeriv i (A j) x) := by rfl

/-- Antisymmetry of the Abelian curvature $2$-form: $\Omega_{ji}(x) = -\Omega_{ij}(x)$. -/
theorem abelianCurvatureForm_antisymm {d : ℕ} (A : Fin d → (Fin d → ℝ) → ℝ)
    (i j : Fin d) (x : Fin d → ℝ) :
    abelianCurvatureForm A j i x = -abelianCurvatureForm A i j x := by
  simp only [abelianCurvatureForm_apply]; ring

/-- Contraction of `abelianCurvatureForm` with the 2D Levi-Civita tensor (,
line 1254): $\Omega_{01} - \Omega_{10} = \partial_1 A_0 - \partial_0 A_1$. -/
theorem abelianCurvatureForm_contract_eps2 (A : Fin 2 → Vec2R → ℝ) (x : Vec2R) :
    abelianCurvatureForm A 0 1 x - abelianCurvatureForm A 1 0 x =
      coordDeriv 1 (A 0) x - coordDeriv 0 (A 1) x := by
  simp only [abelianCurvatureForm_apply]; ring

/-- Along a curve $\gamma(t)$, if $V(t) = r e^{i \phi(t)}$ ($r \neq 0$) satisfies the
parallel-transport ODE $V'(t) = i \left(\sum_j A_j(\gamma(t)) \dot{\gamma}_j(t)\right) V(t)$,
then $\phi'(t) = \sum_j A_j(\gamma(t)) \dot{\gamma}_j(t)$. -/
theorem parallelTransport_phase_deriv {d : ℕ} {A : Fin d → (Fin d → ℝ) → ℝ}
    {γ : ℝ → Fin d → ℝ} {φ : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) {t : ℝ}
    (hφ : DifferentiableAt ℝ φ t)
    (hode : deriv (fun s ↦ (r : ℂ) * Complex.exp (Complex.I * (φ s : ℂ))) t =
      Complex.I * ((∑ j : Fin d, A j (γ t) * deriv (fun s ↦ γ s j) t : ℝ) : ℂ) *
        ((r : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)))) :
    deriv φ t = ∑ j : Fin d, A j (γ t) * deriv (fun s ↦ γ s j) t := by
  have hφC : HasDerivAt (fun s ↦ Complex.I * (φ s : ℂ))
      (Complex.I * ((deriv φ t : ℝ) : ℂ)) t := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hφ.hasDerivAt
    simpa using h1.const_mul Complex.I
  have hexp : HasDerivAt (fun s ↦ (r : ℂ) * Complex.exp (Complex.I * (φ s : ℂ)))
      ((r : ℂ) * (Complex.exp (Complex.I * (φ t : ℂ)) * (Complex.I * ((deriv φ t : ℝ) : ℂ))))
      t :=
    ((Complex.hasDerivAt_exp (Complex.I * (φ t : ℂ))).comp t hφC).const_mul (r : ℂ)
  rw [hexp.deriv] at hode
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hVne : (r : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)) ≠ 0 :=
    mul_ne_zero hrC (Complex.exp_ne_zero _)
  have hIVne : Complex.I * ((r : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero hVne
  have hC : ((deriv φ t : ℝ) : ℂ) * (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)))) =
      ((∑ j : Fin d, A j (γ t) * deriv (fun s ↦ γ s j) t : ℝ) : ℂ) *
        (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)))) := by
    calc ((deriv φ t : ℝ) : ℂ) * (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))))
        = (r : ℂ) * (Complex.exp (Complex.I * (φ t : ℂ)) *
            (Complex.I * ((deriv φ t : ℝ) : ℂ))) := by ring
      _ = Complex.I * ((∑ j : Fin d, A j (γ t) * deriv (fun s ↦ γ s j) t : ℝ) : ℂ) *
            ((r : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))) := hode
      _ = ((∑ j : Fin d, A j (γ t) * deriv (fun s ↦ γ s j) t : ℝ) : ℂ) *
            (Complex.I * ((r : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)))) := by ring
  exact Complex.ofReal_injective (mul_right_cancel₀ hIVne hC)

/-- Integrated Abelian parallel-transport phase along a curve:
$\phi(b) - \phi(a) = \int_a^b \sum_j A_j(\gamma(t)) \dot{\gamma}_j(t)\,\mathrm{d}t$, and
$V(b) = e^{i (\phi(b) - \phi(a))} V(a)$. -/
theorem parallelTransport_phase_integral {d : ℕ} {A : Fin d → (Fin d → ℝ) → ℝ}
    {γ : ℝ → Fin d → ℝ} {φ : ℝ → ℝ} {r a b : ℝ} (hr : r ≠ 0)
    (hφ : ∀ t ∈ Set.uIcc a b, DifferentiableAt ℝ φ t)
    (hint : IntervalIntegrable
      (fun t ↦ ∑ j : Fin d, A j (γ t) * deriv (fun s ↦ γ s j) t) volume a b)
    (hode : ∀ t ∈ Set.uIcc a b,
      deriv (fun s ↦ (r : ℂ) * Complex.exp (Complex.I * (φ s : ℂ))) t =
        Complex.I * ((∑ j : Fin d, A j (γ t) * deriv (fun s ↦ γ s j) t : ℝ) : ℂ) *
          ((r : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)))) :
    φ b - φ a = ∫ t in a..b, ∑ j : Fin d, A j (γ t) * deriv (fun s ↦ γ s j) t ∧
      (r : ℂ) * Complex.exp (Complex.I * (φ b : ℂ)) =
        Complex.exp (Complex.I * ((φ b - φ a : ℝ) : ℂ)) *
          ((r : ℂ) * Complex.exp (Complex.I * (φ a : ℂ))) := by
  have hcongr : Set.EqOn (deriv φ)
      (fun t ↦ ∑ j : Fin d, A j (γ t) * deriv (fun s ↦ γ s j) t) (Set.uIcc a b) :=
    fun t ht ↦ parallelTransport_phase_deriv hr (hφ t ht) (hode t ht)
  have hφ_int : IntervalIntegrable (deriv φ) volume a b :=
    hint.congr (fun t ht ↦ (hcongr (Set.uIoc_subset_uIcc ht)).symm)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hφ t ht).hasDerivAt) hφ_int
  rw [intervalIntegral.integral_congr hcongr] at hftc
  refine ⟨hftc.symm, ?_⟩
  push_cast
  rw [mul_sub, ← mul_assoc, mul_comm (Complex.exp _) (r : ℂ), mul_assoc, ← Complex.exp_add]
  congr 2; ring

private def prodToVec2CLE : (ℝ × ℝ) ≃L[ℝ] Vec2R where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp
  left_inv p := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_; fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  continuous_invFun := Continuous.prodMk (continuous_apply 0) (continuous_apply 1)

private lemma fderiv_comp_prodToVec2CLE {f : Vec2R → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (prodToVec2CLE p)) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ f (prodToVec2CLE q)) p (1, 0) =
        coordDeriv 0 f (prodToVec2CLE p) ∧
      fderiv ℝ (fun q : ℝ × ℝ ↦ f (prodToVec2CLE q)) p (0, 1) =
        coordDeriv 1 f (prodToVec2CLE p) := by
  have hc := hf.hasFDerivAt.comp p (prodToVec2CLE.toContinuousLinearMap.hasFDerivAt)
  have hfun : (f ∘ prodToVec2CLE) = fun q : ℝ × ℝ ↦ f (prodToVec2CLE q) := rfl
  rw [← hfun, hc.fderiv]
  have h0 : (prodToVec2CLE : (ℝ × ℝ) → Vec2R) (1, 0) = stdBasis 0 := by
    ext i; fin_cases i <;> simp [prodToVec2CLE, stdBasis_apply]
  have h1 : (prodToVec2CLE : (ℝ × ℝ) → Vec2R) (0, 1) = stdBasis 1 := by
    ext i; fin_cases i <;> simp [prodToVec2CLE, stdBasis_apply]
  exact ⟨by simp [coordDeriv_apply, h0], by simp [coordDeriv_apply, h1]⟩

/-- Green's theorem on a rectangle $[a_1, b_1] \times [a_2, b_2]$ for a $C^1$ connection $A$
via `TauCeti.integral_fderiv_sub_fderiv_Icc`: the counterclockwise boundary integral
$\oint_{\partial R} A \cdot \mathrm{d}x$ equals
$\int_{a_1}^{b_1} \int_{a_2}^{b_2} (\partial_0 A_1 - \partial_1 A_0)\,\mathrm{d}y\,\mathrm{d}x
= -\int_{a_1}^{b_1} \int_{a_2}^{b_2} (\Omega_{01} - \Omega_{10})\,\mathrm{d}y\,\mathrm{d}x$. -/
theorem abelianLoop_rect_greens {A : Fin 2 → Vec2R → ℝ} {U : Set Vec2R}
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    (hU : IsOpen U) (hA0 : ContDiffOn ℝ 1 (A 0) U) (hA1 : ContDiffOn ℝ 1 (A 1) U)
    (hR : ∀ x ∈ Set.Icc a₁ b₁, ∀ y ∈ Set.Icc a₂ b₂, ![x, y] ∈ U) :
    (∫ x in a₁..b₁, A 0 ![x, a₂]) + (∫ y in a₂..b₂, A 1 ![b₁, y]) -
        (∫ x in a₁..b₁, A 0 ![x, b₂]) - (∫ y in a₂..b₂, A 1 ![a₁, y]) =
      ∫ x in a₁..b₁, ∫ y in a₂..b₂,
        (coordDeriv 0 (A 1) ![x, y] - coordDeriv 1 (A 0) ![x, y]) ∧
    (∫ x in a₁..b₁, A 0 ![x, a₂]) + (∫ y in a₂..b₂, A 1 ![b₁, y]) -
        (∫ x in a₁..b₁, A 0 ![x, b₂]) - (∫ y in a₂..b₂, A 1 ![a₁, y]) =
      -(∫ x in a₁..b₁, ∫ y in a₂..b₂,
        (abelianCurvatureForm A 0 1 ![x, y] - abelianCurvatureForm A 1 0 ![x, y])) := by
  let U' : Set (ℝ × ℝ) := prodToVec2CLE ⁻¹' U
  let fs : ℝ × ℝ → ℝ := fun p ↦ A 0 (prodToVec2CLE p)
  let ft : ℝ × ℝ → ℝ := fun p ↦ A 1 (prodToVec2CLE p)
  have hU' : IsOpen U' := hU.preimage prodToVec2CLE.continuous
  have hfs : ContDiffOn ℝ 1 fs U' :=
    hA0.comp prodToVec2CLE.toContinuousLinearMap.contDiff.contDiffOn (fun _ hp ↦ hp)
  have hft : ContDiffOn ℝ 1 ft U' :=
    hA1.comp prodToVec2CLE.toContinuousLinearMap.contDiff.contDiffOn (fun _ hp ↦ hp)
  have hab : (a₁, a₂) ≤ (b₁, b₂) := ⟨ha₁, ha₂⟩
  have habU' : Set.Icc (a₁, a₂) (b₁, b₂) ⊆ U' := by
    intro p hp
    rw [Set.Icc_prod_eq] at hp
    exact hR p.1 hp.1 p.2 hp.2
  have hgreen := TauCeti.integral_fderiv_sub_fderiv_Icc hU' hfs hft hab habU'
  have hint_Icc : IntegrableOn (fun z : ℝ × ℝ ↦ fderiv ℝ ft z (1, 0) - fderiv ℝ fs z (0, 1))
      (Set.Icc (a₁, a₂) (b₁, b₂)) :=
    TauCeti.integrableOn_fderiv_sub_fderiv_Icc hU' hfs hft habU'
  have hcongr_Icc : Set.EqOn
      (fun z : ℝ × ℝ ↦ fderiv ℝ ft z (1, 0) - fderiv ℝ fs z (0, 1))
      (fun z : ℝ × ℝ ↦ coordDeriv 0 (A 1) ![z.1, z.2] - coordDeriv 1 (A 0) ![z.1, z.2])
      (Set.Icc (a₁, a₂) (b₁, b₂)) := by
    intro z hz
    have hmem : prodToVec2CLE z ∈ U := habU' hz
    have h0d : DifferentiableAt ℝ (A 0) (prodToVec2CLE z) :=
      ((hA0 (prodToVec2CLE z) hmem).differentiableWithinAt one_ne_zero).differentiableAt
        (hU.mem_nhds hmem)
    have h1d : DifferentiableAt ℝ (A 1) (prodToVec2CLE z) :=
      ((hA1 (prodToVec2CLE z) hmem).differentiableWithinAt one_ne_zero).differentiableAt
        (hU.mem_nhds hmem)
    dsimp only
    change fderiv ℝ (fun q : ℝ × ℝ ↦ A 1 (prodToVec2CLE q)) z (1, 0) -
        fderiv ℝ (fun q : ℝ × ℝ ↦ A 0 (prodToVec2CLE q)) z (0, 1) = _
    rw [(fderiv_comp_prodToVec2CLE h1d).1, (fderiv_comp_prodToVec2CLE h0d).2]
    rfl
  have hint_prod : IntegrableOn
      (fun z : ℝ × ℝ ↦ coordDeriv 0 (A 1) ![z.1, z.2] - coordDeriv 1 (A 0) ![z.1, z.2])
      (Set.Icc (a₁, a₂).1 (b₁, b₂).1 ×ˢ Set.Icc (a₁, a₂).2 (b₁, b₂).2)
      (Measure.prod volume volume) := by
    change IntegrableOn
      (fun z : ℝ × ℝ ↦ coordDeriv 0 (A 1) ![z.1, z.2] - coordDeriv 1 (A 0) ![z.1, z.2])
      (Set.Icc (a₁, a₂).1 (b₁, b₂).1 ×ˢ Set.Icc (a₁, a₂).2 (b₁, b₂).2) volume
    rw [← Set.Icc_prod_eq]
    exact hint_Icc.congr_fun hcongr_Icc measurableSet_Icc
  have hset_eq :
      ∫ z in Set.Icc (a₁, a₂) (b₁, b₂), (fderiv ℝ ft z (1, 0) - fderiv ℝ fs z (0, 1)) =
        ∫ x in a₁..b₁, ∫ y in a₂..b₂,
          (coordDeriv 0 (A 1) ![x, y] - coordDeriv 1 (A 0) ![x, y]) := by
    rw [setIntegral_congr_fun measurableSet_Icc hcongr_Icc, Set.Icc_prod_eq]
    change ∫ z in Set.Icc (a₁, a₂).1 (b₁, b₂).1 ×ˢ Set.Icc (a₁, a₂).2 (b₁, b₂).2,
        (coordDeriv 0 (A 1) ![z.1, z.2] - coordDeriv 1 (A 0) ![z.1, z.2])
        ∂(Measure.prod volume volume) = _
    rw [setIntegral_prod _ hint_prod]
    simp only [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha₁,
      ← intervalIntegral.integral_of_le ha₂]
  have hfirst :
      (∫ x in a₁..b₁, A 0 ![x, a₂]) + (∫ y in a₂..b₂, A 1 ![b₁, y]) -
          (∫ x in a₁..b₁, A 0 ![x, b₂]) - (∫ y in a₂..b₂, A 1 ![a₁, y]) =
        ∫ x in a₁..b₁, ∫ y in a₂..b₂,
          (coordDeriv 0 (A 1) ![x, y] - coordDeriv 1 (A 0) ![x, y]) := by
    simpa [fs, ft, prodToVec2CLE] using hgreen.symm.trans hset_eq
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hneg :
      (fun x : ℝ ↦ ∫ y in a₂..b₂,
        (coordDeriv 0 (A 1) ![x, y] - coordDeriv 1 (A 0) ![x, y])) =
      fun x : ℝ ↦ -(∫ y in a₂..b₂,
        (abelianCurvatureForm A 0 1 ![x, y] - abelianCurvatureForm A 1 0 ![x, y])) := by
    ext x
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [abelianCurvatureForm_contract_eps2]; ring
  rw [hneg, intervalIntegral.integral_neg]

/-- Infinitesimal square-loop limit (`s → 0⁺`): for $C^1$ connection $A$ near $x$, dividing the
counterclockwise boundary integral around $[x_0, x_0 + s] \times [x_1, x_1 + s]$ by $s^2$
converges to $\partial_0 A_1(x) - \partial_1 A_0(x) = -(\Omega_{01}(x) - \Omega_{10}(x))$. -/
theorem abelianLoop_square_limit {A : Fin 2 → Vec2R → ℝ} {x : Vec2R}
    (hA0 : ContDiffAt ℝ 1 (A 0) x) (hA1 : ContDiffAt ℝ 1 (A 1) x) :
    Tendsto (fun s : ℝ ↦ (s ^ 2)⁻¹ *
        ((∫ u in x 0..(x 0 + s), A 0 ![u, x 1]) +
          (∫ v in x 1..(x 1 + s), A 1 ![x 0 + s, v]) -
          (∫ u in x 0..(x 0 + s), A 0 ![u, x 1 + s]) -
          (∫ v in x 1..(x 1 + s), A 1 ![x 0, v])))
      (𝓝[>] (0 : ℝ))
      (𝓝 (coordDeriv 0 (A 1) x - coordDeriv 1 (A 0) x)) := by
  obtain ⟨u₀, hu₀, hA0_on⟩ := hA0.contDiffOn (m := 1) le_rfl (by decide)
  obtain ⟨u₁, hu₁, hA1_on⟩ := hA1.contDiffOn (m := 1) le_rfl (by decide)
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (Filter.inter_mem hu₀ hu₁)
  have hA0_U : ContDiffOn ℝ 1 (A 0) U := hA0_on.mono (hUsub.trans Set.inter_subset_left)
  have hA1_U : ContDiffOn ℝ 1 (A 1) U := hA1_on.mono (hUsub.trans Set.inter_subset_right)
  have hball_U : ∃ δ > 0, Metric.ball x δ ⊆ U := Metric.isOpen_iff.mp hUopen x hxU
  obtain ⟨δ, hδpos, hball⟩ := hball_U
  let F : Vec2R → ℝ := fun y ↦ coordDeriv 0 (A 1) y - coordDeriv 1 (A 0) y
  have hF_cont : ContinuousOn F U := by
    have h10 : ContinuousOn (fun y ↦ coordDeriv 0 (A 1) y) U := by
      simpa [coordDeriv_apply] using
        (hA1_U.continuousOn_fderiv_of_isOpen hUopen le_rfl).clm_apply
          (continuousOn_const (c := stdBasis 0))
    have h01 : ContinuousOn (fun y ↦ coordDeriv 1 (A 0) y) U := by
      simpa [coordDeriv_apply] using
        (hA0_U.continuousOn_fderiv_of_isOpen hUopen le_rfl).clm_apply
          (continuousOn_const (c := stdBasis 1))
    exact h10.sub h01
  have hF_ca : ContinuousAt F x := hF_cont.continuousAt (hUopen.mem_nhds hxU)
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hηpos, hη⟩ := Metric.continuousAt_iff.mp hF_ca ε hε
  refine ⟨min (δ / 2) (η / 2), lt_min (half_pos hδpos) (half_pos hηpos), ?_⟩
  intro s hs_pos hs_lt
  have hs0 : (0 : ℝ) < s := Set.mem_Ioi.mp hs_pos
  have hs_δ : s < δ / 2 := lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hs0] using hs_lt)
    (min_le_left _ _)
  have hs_η : s < η / 2 := lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hs0] using hs_lt)
    (min_le_right _ _)
  have hR_sub : ∀ u ∈ Set.Icc (x 0) (x 0 + s), ∀ v ∈ Set.Icc (x 1) (x 1 + s),
      ![u, v] ∈ U := by
    intro u hu v hv
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hδpos, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [Matrix.cons_val_zero, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
      linarith [hu.2, hs_δ]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq]
      rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2, hs_δ]
  have hgreen := (abelianLoop_rect_greens (ha₁ := by linarith) (ha₂ := by linarith)
    hUopen hA0_U hA1_U hR_sub).1
  rw [hgreen]
  have hF_bd : ∀ u ∈ Set.Icc (x 0) (x 0 + s), ∀ v ∈ Set.Icc (x 1) (x 1 + s),
      ‖F ![u, v] - F x‖ < ε := by
    intro u hu v hv
    apply hη
    rw [dist_pi_lt_iff hηpos, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [Matrix.cons_val_zero, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]
      linarith [hu.2, hs_η]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq]
      rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2, hs_η]
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Vec2R)) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have hFg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F ![p.1, p.2])
      (Set.Icc (x 0) (x 0 + s) ×ˢ Set.Icc (x 1) (x 1 + s)) :=
    hF_cont.comp hg_cont.continuousOn fun p hp ↦ hR_sub p.1 hp.1 p.2 hp.2
  have hbox_ne : (Set.Icc (x 0) (x 0 + s) ×ˢ Set.Icc (x 1) (x 1 + s)).Nonempty :=
    ⟨(x 0, x 1), ⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  have hcomp : IsCompact (Set.Icc (x 0) (x 0 + s) ×ˢ Set.Icc (x 1) (x 1 + s)) :=
    isCompact_Icc.prod isCompact_Icc
  have hconst : (∫ u in x 0..(x 0 + s), ∫ v in x 1..(x 1 + s), F x) = s ^ 2 * F x := by
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]; ring
  have hdiff_eq : (s ^ 2)⁻¹ * (∫ u in x 0..(x 0 + s), ∫ v in x 1..(x 1 + s), F ![u, v]) - F x =
      (s ^ 2)⁻¹ * (∫ u in x 0..(x 0 + s), ∫ v in x 1..(x 1 + s), (F ![u, v] - F x)) := by
    have hint_v : ∀ u ∈ Set.uIcc (x 0) (x 0 + s),
        IntervalIntegrable (fun v ↦ F ![u, v]) volume (x 1) (x 1 + s) := by
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact (hFg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun v hv ↦ ⟨hu, hv⟩).intervalIntegrable_of_Icc (by linarith)
    have hint_u : IntervalIntegrable (fun u ↦ ∫ v in x 1..(x 1 + s), F ![u, v])
        volume (x 0) (x 0 + s) := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
      rw [Metric.continuousOn_iff]
      intro u hu ε₁ hε₁
      have huc := Metric.uniformContinuousOn_iff.mp
        (hcomp.uniformContinuousOn_of_continuous hFg_cont)
      obtain ⟨δ₁, hδ₁, huc_bd⟩ := huc (ε₁ / (2 * s)) (by positivity)
      refine ⟨δ₁, hδ₁, fun u' hu' hdist ↦ ?_⟩
      have hu_uIcc : u ∈ Set.uIcc (x 0) (x 0 + s) := by rwa [Set.uIcc_of_le (by linarith)]
      have hu'_uIcc : u' ∈ Set.uIcc (x 0) (x 0 + s) := by rwa [Set.uIcc_of_le (by linarith)]
      rw [Real.dist_eq, ← Real.norm_eq_abs,
        ← intervalIntegral.integral_sub (hint_v u' hu'_uIcc) (hint_v u hu_uIcc)]
      have hpt : ∀ v ∈ Set.uIoc (x 1) (x 1 + s), ‖F ![u', v] - F ![u, v]‖ ≤ ε₁ / (2 * s) := by
        intro v hv
        rw [Set.uIoc_of_le (by linarith)] at hv
        have hv_icc : v ∈ Set.Icc (x 1) (x 1 + s) := Set.Ioc_subset_Icc_self hv
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        refine le_of_lt (huc_bd (u', v) ⟨hu', hv_icc⟩ (u, v) ⟨hu, hv_icc⟩ ?_)
        rw [Prod.dist_eq, max_lt_iff, dist_self]
        exact ⟨hdist, hδ₁⟩
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [add_sub_cancel_left, abs_of_pos hs0] at hle
      calc ‖∫ v in x 1..(x 1 + s), (F ![u', v] - F ![u, v])‖
          ≤ (ε₁ / (2 * s)) * s := hle
        _ = ε₁ / 2 := by field_simp [hs0.ne']
        _ < ε₁ := half_lt_self hε₁
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0.ne'
    have hsub1 : (∫ u in x 0..(x 0 + s), ∫ v in x 1..(x 1 + s), (F ![u, v] - F x)) =
        (∫ u in x 0..(x 0 + s), (∫ v in x 1..(x 1 + s), F ![u, v]) -
          ∫ v in x 1..(x 1 + s), F x) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      exact intervalIntegral.integral_sub (hint_v u hu) intervalIntegrable_const
    rw [hsub1, intervalIntegral.integral_sub hint_u intervalIntegrable_const, hconst, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hs2, one_mul]
  have hcont_norm : ContinuousOn (fun p : ℝ × ℝ ↦ ‖F ![p.1, p.2] - F x‖)
      (Set.Icc (x 0) (x 0 + s) ×ˢ Set.Icc (x 1) (x 1 + s)) :=
    (hFg_cont.sub continuousOn_const).norm
  obtain ⟨p₀, hp₀, hp₀_max⟩ := hcomp.exists_isMaxOn hbox_ne hcont_norm
  have hM_lt : ‖F ![p₀.1, p₀.2] - F x‖ < ε := hF_bd p₀.1 hp₀.1 p₀.2 hp₀.2
  have hnorm_inner : ∀ u ∈ Set.uIcc (x 0) (x 0 + s),
      ‖∫ v in x 1..(x 1 + s), (F ![u, v] - F x)‖ ≤ ‖F ![p₀.1, p₀.2] - F x‖ * s := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hbd : ∀ v ∈ Set.uIoc (x 1) (x 1 + s),
        ‖F ![u, v] - F x‖ ≤ ‖F ![p₀.1, p₀.2] - F x‖ := by
      intro v hv
      rw [Set.uIoc_of_le (by linarith)] at hv
      exact hp₀_max (Set.mk_mem_prod hu (Set.Ioc_subset_Icc_self hv))
    simpa [abs_of_pos hs0, add_sub_cancel_left] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hnorm_outer :
      ‖∫ u in x 0..(x 0 + s), ∫ v in x 1..(x 1 + s), (F ![u, v] - F x)‖ ≤
        (‖F ![p₀.1, p₀.2] - F x‖ * s) * s := by
    have hbd : ∀ u ∈ Set.uIoc (x 0) (x 0 + s),
        ‖∫ v in x 1..(x 1 + s), (F ![u, v] - F x)‖ ≤ ‖F ![p₀.1, p₀.2] - F x‖ * s :=
      fun u hu ↦ hnorm_inner u (Set.uIoc_subset_uIcc hu)
    simpa [abs_of_pos hs0, add_sub_cancel_left] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.dist_eq, hdiff_eq, ← Real.norm_eq_abs, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
  calc (s ^ 2)⁻¹ * ‖∫ u in x 0..(x 0 + s), ∫ v in x 1..(x 1 + s), (F ![u, v] - F x)‖
      ≤ (s ^ 2)⁻¹ * ((‖F ![p₀.1, p₀.2] - F x‖ * s) * s) :=
        mul_le_mul_of_nonneg_left hnorm_outer (inv_nonneg.mpr (sq_nonneg s))
    _ = ‖F ![p₀.1, p₀.2] - F x‖ := by
        have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0.ne'
        field_simp [hs2]
    _ < ε := hM_lt

/-- Orientation counterexample for  and
(lines 1250, 1254): for $A(x, y) = (0, x)$ on $[0, 1]^2$, the counterclockwise boundary
integral $\oint_{\partial [0,1]^2} A \cdot \mathrm{d}x$ equals $+1$, whereas
$\iint_{[0,1]^2} (\partial_y A_x - \partial_x A_y) = \iint_{[0,1]^2} \Omega_{ij}\varepsilon_{ij} =
  -1$. -/
theorem abelianLoop_orientation_sign_counterexample :
    let A : Fin 2 → Vec2R → ℝ := fun j x ↦ if j = 0 then 0 else x 0
    ((∫ u in (0 : ℝ)..1, A 0 ![u, 0]) + (∫ v in (0 : ℝ)..1, A 1 ![1, v]) -
      (∫ u in (0 : ℝ)..1, A 0 ![u, 1]) - (∫ v in (0 : ℝ)..1, A 1 ![0, v])) = 1 ∧
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (coordDeriv 1 (A 0) ![u, v] - coordDeriv 0 (A 1) ![u, v])) = -1 ∧
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      (abelianCurvatureForm A 0 1 ![u, v] - abelianCurvatureForm A 1 0 ![u, v])) = -1 := by
  intro A
  have hd0 : ∀ y : Vec2R, coordDeriv 1 (A 0) y = 0 := fun y ↦ by
    change coordDeriv 1 (fun _ : Vec2R ↦ (0 : ℝ)) y = 0
    rw [coordDeriv_const]
  have hd1 : ∀ y : Vec2R, coordDeriv 0 (A 1) y = 1 := fun y ↦ by
    change coordDeriv 0 (fun z : Vec2R ↦ z 0) y = 1
    simpa using coordDeriv_comp_proj 0 0 y (hasDerivAt_id (y 0))
  refine ⟨?_, ?_, ?_⟩
  · simp [A]
  · simp_rw [hd0, hd1]; simp
  · simp_rw [abelianCurvatureForm_contract_eps2, hd0, hd1]; simp

/-! #### Dipole Radiation Polarization and Nodal Axis -/

/-- Transverse far-field dipole projection $p - (e_r \cdot p)\,e_r$ orthogonal to the observation
direction $e_r$. -/
def dipoleTransverseProj (p er : Vec3R) : Vec3R := p - (er ⬝ᵥ p) • er

lemma dipoleTransverseProj_def (p er : Vec3R) :
    dipoleTransverseProj p er = p - (er ⬝ᵥ p) • er := by rfl

@[simp, grind =]
lemma dipoleTransverseProj_apply (p er : Vec3R) :
    dipoleTransverseProj p er = p - (er ⬝ᵥ p) • er := by rfl

/-- Normalized far-field electric-dipole polarization unit vector
$\frac{p - (e_r \cdot p)\,e_r}{\sqrt{p \cdot p - (e_r \cdot p)^2}}$. -/
noncomputable def dipolePolarization (p er : Vec3R) : Vec3R :=
  (Real.sqrt (p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2))⁻¹ • dipoleTransverseProj p er

lemma dipolePolarization_def (p er : Vec3R) :
    dipolePolarization p er =
      (Real.sqrt (p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2))⁻¹ • dipoleTransverseProj p er := by rfl

@[simp, grind =]
lemma dipolePolarization_apply (p er : Vec3R) :
    dipolePolarization p er =
      (Real.sqrt (p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2))⁻¹ • dipoleTransverseProj p er := by rfl

/-- For any unit radial direction $e_r$, the transverse dipole projection is orthogonal to
$e_r$. -/
theorem dipoleTransverseProj_dot_radial {p er : Vec3R} (her : er ⬝ᵥ er = 1) :
    er ⬝ᵥ dipoleTransverseProj p er = 0 := by
  simp only [dipoleTransverseProj_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul, her,
    mul_one, sub_self]

/-- Squared Euclidean norm of the transverse dipole projection for a unit radial vector $e_r$:
$\|p - (e_r \cdot p)\,e_r\|^2 = p \cdot p - (e_r \cdot p)^2$. -/
theorem dipoleTransverseProj_dot_self {p er : Vec3R} (her : er ⬝ᵥ er = 1) :
    dipoleTransverseProj p er ⬝ᵥ dipoleTransverseProj p er = p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2 := by
  simp only [dipoleTransverseProj_apply, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, her, mul_one, dotProduct_comm p er]; ring

/-- For a nonzero dipole moment $p \in \mathbb{R}^3$ and unit radial direction $e_r \in S^2$, the
transverse far-field projection vanishes if and only if $e_r$ points along the dipole axis
($e_r = \pm p / \|p\|$). -/
theorem dipoleTransverseProj_eq_zero_iff {p er : Vec3R} (hp : p ≠ 0) (her : er ⬝ᵥ er = 1) :
    dipoleTransverseProj p er = 0 ↔
      er = (Real.sqrt (p ⬝ᵥ p))⁻¹ • p ∨ er = -((Real.sqrt (p ⬝ᵥ p))⁻¹ • p) := by
  have hp_pos : 0 < p ⬝ᵥ p := normSqR_pos hp
  have hs_ne : Real.sqrt (p ⬝ᵥ p) ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
  have hs_sq : Real.sqrt (p ⬝ᵥ p) ^ 2 = p ⬝ᵥ p := Real.sq_sqrt hp_pos.le
  constructor
  · intro h0
    have hpe : p = (er ⬝ᵥ p) • er := sub_eq_zero.mp (by simpa [dipoleTransverseProj_apply] using h0)
    have hsq : (er ⬝ᵥ p) ^ 2 = Real.sqrt (p ⬝ᵥ p) ^ 2 := by
      have hnorm := dipoleTransverseProj_dot_self (p := p) her
      rw [h0, zero_dotProduct] at hnorm; linarith [hs_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      calc er = (Real.sqrt (p ⬝ᵥ p))⁻¹ • ((er ⬝ᵥ p) • er) := by
            rw [hpos, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
        _ = (Real.sqrt (p ⬝ᵥ p))⁻¹ • p := by rw [← hpe]
    · right
      have hp' : p = (-Real.sqrt (p ⬝ᵥ p)) • er := by rw [← hneg]; exact hpe
      calc er = -((Real.sqrt (p ⬝ᵥ p))⁻¹ • ((-Real.sqrt (p ⬝ᵥ p)) • er)) := by
            rw [smul_smul, mul_neg, inv_mul_cancel₀ hs_ne, neg_smul, neg_neg, one_smul]
        _ = -((Real.sqrt (p ⬝ᵥ p))⁻¹ • p) := by rw [← hp']
  · have hcoeff : (Real.sqrt (p ⬝ᵥ p))⁻¹ * (p ⬝ᵥ p) * (Real.sqrt (p ⬝ᵥ p))⁻¹ = 1 := by
      calc (Real.sqrt (p ⬝ᵥ p))⁻¹ * (p ⬝ᵥ p) * (Real.sqrt (p ⬝ᵥ p))⁻¹
          = (Real.sqrt (p ⬝ᵥ p))⁻¹ * (Real.sqrt (p ⬝ᵥ p) * Real.sqrt (p ⬝ᵥ p)) *
              (Real.sqrt (p ⬝ᵥ p))⁻¹ := by rw [Real.mul_self_sqrt hp_pos.le]
        _ = ((Real.sqrt (p ⬝ᵥ p))⁻¹ * Real.sqrt (p ⬝ᵥ p)) *
              (Real.sqrt (p ⬝ᵥ p) * (Real.sqrt (p ⬝ᵥ p))⁻¹) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hs_ne, mul_inv_cancel₀ hs_ne, mul_one]
    rintro (rfl | rfl)
    · rw [dipoleTransverseProj_apply, smul_dotProduct, smul_eq_mul, smul_smul, hcoeff, one_smul,
        sub_self]
    · rw [dipoleTransverseProj_apply, neg_dotProduct, smul_dotProduct, smul_eq_mul, smul_neg,
        neg_smul, neg_neg, smul_smul, hcoeff, one_smul, sub_self]

/-- Away from the two antipodal dipole-axis nodes, the normalized dipole polarization vector has
unit Euclidean length and is orthogonal to the radial direction $e_r$. -/
theorem dipolePolarization_dot_self {p er : Vec3R} (her : er ⬝ᵥ er = 1)
    (hne : dipoleTransverseProj p er ≠ 0) :
    dipolePolarization p er ⬝ᵥ dipolePolarization p er = 1 ∧
      er ⬝ᵥ dipolePolarization p er = 0 := by
  have hpos : 0 < p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2 := by
    rw [← dipoleTransverseProj_dot_self her]; exact normSqR_pos hne
  have hs_ne : Real.sqrt (p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine ⟨?_, ?_⟩
  · rw [dipolePolarization_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dipoleTransverseProj_dot_self her]
    calc (Real.sqrt (p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2))⁻¹ *
          ((Real.sqrt (p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2))⁻¹ * (p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2))
        = (Real.sqrt (p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2) ^ 2)⁻¹ * (p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2) := by ring
      _ = (p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2)⁻¹ * (p ⬝ᵥ p - (er ⬝ᵥ p) ^ 2) := by
          rw [Real.sq_sqrt hpos.le]
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · rw [dipolePolarization_apply, dotProduct_smul, dipoleTransverseProj_dot_radial her, smul_zero]

/-- On the sphere $e_r = \mathrm{sphericalNormal}(\theta, \phi)$ away from the poles
($0 < \sin\theta$), the normalized dipole polarization for $p = e_z = (0, 0, 1)$ simplifies to
$(-\cos\theta\cos\phi, -\cos\theta\sin\phi, \sin\theta)$. -/
theorem dipolePolarization_ez_spherical {θ : ℝ} (hsin : 0 < Real.sin θ) (φ : ℝ) :
    dipolePolarization ![0, 0, 1] (sphericalNormal θ φ) =
      ![-Real.cos θ * Real.cos φ, -Real.cos θ * Real.sin φ, Real.sin θ] := by
  have hdot : sphericalNormal θ φ ⬝ᵥ (![0, 0, 1] : Vec3R) = Real.cos θ := by
    simp [dotProduct, Fin.sum_univ_three, sphericalNormal_zero, sphericalNormal_one,
      sphericalNormal_two]
  have hpp : (![0, 0, 1] : Vec3R) ⬝ᵥ (![0, 0, 1] : Vec3R) = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
    linear_combination -Real.sin_sq_add_cos_sq θ
  have hsqrt : Real.sqrt ((![0, 0, 1] : Vec3R) ⬝ᵥ (![0, 0, 1] : Vec3R) -
      (sphericalNormal θ φ ⬝ᵥ (![0, 0, 1] : Vec3R)) ^ 2) = Real.sin θ := by
    rw [hpp, hdot, hsq, Real.sqrt_sq hsin.le]
  have hsne : Real.sin θ ≠ 0 := hsin.ne'
  ext k
  rw [dipolePolarization_apply, Pi.smul_apply, smul_eq_mul, hsqrt, dipoleTransverseProj_apply,
    hdot]
  fin_cases k
  · simp only [Fin.zero_eta, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sphericalNormal_zero,
      Matrix.cons_val_zero, zero_sub]
    field_simp [hsne]
  · simp only [Fin.mk_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sphericalNormal_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, zero_sub]
    field_simp [hsne]
  · simp only [Fin.reduceFinMk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sphericalNormal_two,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [← sq, hsq]
    field_simp [hsne]

private lemma windingNumber_planarCircle_zero {R : ℝ} (hR : R ≠ 0) :
    TauCeti.Contour.windingNumber
      (fun φ : ℝ ↦ planarComplexEquiv ![R * Real.cos φ, R * Real.sin φ]) 0 (2 * Real.pi) 0 = 1 := by
  have hfun : (fun φ : ℝ ↦ planarComplexEquiv ![R * Real.cos φ, R * Real.sin φ]) =
      circleMap 0 R := by
    ext φ; rw [circleMap, zero_add, Complex.exp_mul_I]
    simp [planarComplexEquiv_apply]; ring
  rw [hfun]
  exact TauCeti.Contour.windingNumber_circleMap_center_eq_one hR

/-- North-pole dipole critical point index $+1$ (`topology-book.tex:290`): as $\theta \to 0^+$,
the horizontal projection of `dipolePolarization ![0, 0, 1] (sphericalNormal θ φ)` approaches
$(-\cos\phi, -\sin\phi)$, and for every $\theta \in (0, \pi/2)$ (as well as in the limit
$\theta \to 0^+$) its counterclockwise winding number around $e_z$ as $\phi$ traverses $[0, 2\pi]$
equals $+1$. -/
theorem dipolePolarization_northPole_index :
    (∀ φ : ℝ,
      Tendsto (fun θ : ℝ ↦
          ![dipolePolarization ![0, 0, 1] (sphericalNormal θ φ) 0,
            dipolePolarization ![0, 0, 1] (sphericalNormal θ φ) 1])
        (𝓝[>] (0 : ℝ)) (𝓝 ![-Real.cos φ, -Real.sin φ])) ∧
    (∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      TauCeti.Contour.windingNumber
        (fun φ : ℝ ↦ planarComplexEquiv
          ![dipolePolarization ![0, 0, 1] (sphericalNormal θ φ) 0,
            dipolePolarization ![0, 0, 1] (sphericalNormal θ φ) 1])
        0 (2 * Real.pi) 0 = 1) ∧
    TauCeti.Contour.windingNumber
      (fun φ : ℝ ↦ planarComplexEquiv ![-Real.cos φ, -Real.sin φ]) 0 (2 * Real.pi) 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ
    have hlim : Tendsto (fun θ : ℝ ↦ ![-Real.cos θ * Real.cos φ, -Real.cos θ * Real.sin φ])
        (𝓝[>] (0 : ℝ)) (𝓝 ![-Real.cos φ, -Real.sin φ]) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_; fin_cases i
      · have hc : Tendsto (fun θ : ℝ ↦ -Real.cos θ * Real.cos φ) (𝓝 (0 : ℝ))
            (𝓝 (-Real.cos 0 * Real.cos φ)) :=
          (Real.continuous_cos.neg.mul continuous_const).continuousAt.tendsto
        simpa using hc.mono_left nhdsWithin_le_nhds
      · have hc : Tendsto (fun θ : ℝ ↦ -Real.cos θ * Real.sin φ) (𝓝 (0 : ℝ))
            (𝓝 (-Real.cos 0 * Real.sin φ)) :=
          (Real.continuous_cos.neg.mul continuous_const).continuousAt.tendsto
        simpa using hc.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) Real.pi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT Real.pi_pos
    filter_upwards [hmem] with θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [dipolePolarization_ez_spherical hsin φ]
    ext i; fin_cases i <;> simp
  · intro θ hθ
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_trans hθ.2 (by linarith [Real.pi_pos]))
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hfun : (fun φ : ℝ ↦ planarComplexEquiv
          ![dipolePolarization ![0, 0, 1] (sphericalNormal θ φ) 0,
            dipolePolarization ![0, 0, 1] (sphericalNormal θ φ) 1]) =
        fun φ : ℝ ↦ planarComplexEquiv ![-Real.cos θ * Real.cos φ, -Real.cos θ * Real.sin φ] := by
      ext φ
      rw [dipolePolarization_ez_spherical hsin φ]
      simp [planarComplexEquiv_apply]
    rw [hfun]
    exact windingNumber_planarCircle_zero (neg_ne_zero.mpr hcos.ne')
  · simpa using windingNumber_planarCircle_zero (R := -1) (by norm_num)

/-- South-pole dipole critical point index $+1$ (`topology-book.tex:290`): as $\theta \to \pi^-$,
the horizontal projection of `dipolePolarization ![0, 0, 1] (sphericalNormal θ φ)` approaches
$(\cos\phi, \sin\phi)$. In the outward-oriented South-pole tangent frame $(e_x, -e_y)$
traversed counterclockwise ($\phi = -\psi$, $\psi \in [0, 2\pi]$), the winding number equals $+1$
for every $\theta \in (\pi/2, \pi)$ as well as in the $\theta \to \pi^-$ limit, so both antipodal
critical points contribute $1 + 1 = 2 = \chi(S^2)$. -/
theorem dipolePolarization_southPole_index :
    (∀ φ : ℝ,
      Tendsto (fun θ : ℝ ↦
          ![dipolePolarization ![0, 0, 1] (sphericalNormal θ φ) 0,
            dipolePolarization ![0, 0, 1] (sphericalNormal θ φ) 1])
        (𝓝[<] Real.pi) (𝓝 ![Real.cos φ, Real.sin φ])) ∧
    (∀ θ ∈ Set.Ioo (Real.pi / 2) Real.pi,
      TauCeti.Contour.windingNumber
        (fun ψ : ℝ ↦ planarComplexEquiv
          ![dipolePolarization ![0, 0, 1] (sphericalNormal θ (-ψ)) 0,
            -(dipolePolarization ![0, 0, 1] (sphericalNormal θ (-ψ)) 1)])
        0 (2 * Real.pi) 0 = 1) ∧
    TauCeti.Contour.windingNumber
      (fun ψ : ℝ ↦ planarComplexEquiv ![Real.cos ψ, Real.sin ψ]) 0 (2 * Real.pi) 0 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ
    have hlim : Tendsto (fun θ : ℝ ↦ ![-Real.cos θ * Real.cos φ, -Real.cos θ * Real.sin φ])
        (𝓝[<] Real.pi) (𝓝 ![Real.cos φ, Real.sin φ]) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_; fin_cases i
      · have hc : Tendsto (fun θ : ℝ ↦ -Real.cos θ * Real.cos φ) (𝓝 Real.pi)
            (𝓝 (-Real.cos Real.pi * Real.cos φ)) :=
          (Real.continuous_cos.neg.mul continuous_const).continuousAt.tendsto
        simpa using hc.mono_left nhdsWithin_le_nhds
      · have hc : Tendsto (fun θ : ℝ ↦ -Real.cos θ * Real.sin φ) (𝓝 Real.pi)
            (𝓝 (-Real.cos Real.pi * Real.sin φ)) :=
          (Real.continuous_cos.neg.mul continuous_const).continuousAt.tendsto
        simpa using hc.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) Real.pi ∈ 𝓝[<] Real.pi := Ioo_mem_nhdsLT Real.pi_pos
    filter_upwards [hmem] with θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    rw [dipolePolarization_ez_spherical hsin φ]
    ext i; fin_cases i <;> simp
  · intro θ hθ
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (lt_trans (by positivity) hθ.1) hθ.2
    have hcos_neg : Real.cos θ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hθ.1 (lt_trans hθ.2 (by linarith [Real.pi_pos]))
    have hfun : (fun ψ : ℝ ↦ planarComplexEquiv
          ![dipolePolarization ![0, 0, 1] (sphericalNormal θ (-ψ)) 0,
            -(dipolePolarization ![0, 0, 1] (sphericalNormal θ (-ψ)) 1)]) =
        fun ψ : ℝ ↦ planarComplexEquiv ![-Real.cos θ * Real.cos ψ, -Real.cos θ * Real.sin ψ] := by
      ext ψ
      rw [dipolePolarization_ez_spherical hsin (-ψ)]
      simp [planarComplexEquiv_apply, Real.cos_neg, Real.sin_neg]
    rw [hfun]
    exact windingNumber_planarCircle_zero (neg_ne_zero.mpr hcos_neg.ne)
  · simpa using windingNumber_planarCircle_zero (R := 1) one_ne_zero

/-- Every plane-wave mode $E_k(x) = (\mathcal{E}\,e) \exp(i k_0 (n \cdot x))$ in the angular
spectrum representation (, line 270) with unit direction
$n \cdot n = 1$ and transverse polarization $n \cdot e = 0$ is divergence-free
($\nabla \cdot E_k = 0$) and satisfies the vector Helmholtz equation
$(\partial_0^2 + \partial_1^2 + \partial_2^2 + k_0^2) E_k = 0$. -/
theorem angularDecomposition_integrand_transverse_helmholtz {k₀ : ℝ} {ℰ : ℂ}
    {n : Vec3R} {e : Vec3C} (hn : n ⬝ᵥ n = 1) (htrans : realToComplexVec n ⬝ᵥ e = 0)
    (x : Vec3R) :
    let Ek : Vec3R → Vec3C := fun y ↦
      Complex.exp (Complex.I * (k₀ : ℂ) * ((n ⬝ᵥ y : ℝ) : ℂ)) • (ℰ • e)
    div3DC Ek x = 0 ∧
      (∑ j : Fin 3, partialDerivC j (partialDerivC j Ek) x) +
        ((k₀ : ℂ) ^ 2) • Ek x = 0 := by
  intro Ek
  have hEk_eq : Ek = fun y ↦ planeWavePhase k₀ n y • (ℰ • e) := rfl
  have hpd_phase (j : Fin 3) (y : Vec3R) :
      partialDerivC j (planeWavePhase k₀ n) y =
        Complex.I * (k₀ : ℂ) * (n j : ℂ) * planeWavePhase k₀ n y := by
    have hg := congrFun (grad3DC_planeWavePhase k₀ n y) j
    simp only [grad3DC_apply, Pi.smul_apply, smul_eq_mul, realToComplexVec_apply] at hg
    rw [hg]; ring
  have hpd_smul (f : Vec3R → ℂ) (v : Vec3C) (y : Vec3R) (hf : DifferentiableAt ℝ f y)
      (j : Fin 3) :
      partialDerivC j (fun z ↦ f z • v) y = partialDerivC j f y • v := by
    let L : ℂ →L[ℝ] Vec3C :=
      { toFun := fun z ↦ z • v
        map_add' := fun a b ↦ add_smul a b v
        map_smul' := fun r a ↦ by ext i; simp [Complex.real_smul]; ring
        cont := continuous_id.smul continuous_const }
    have hc : (L ∘ f) = fun z ↦ f z • v := rfl
    rw [partialDerivC_apply, partialDerivC_apply, ← hc,
      (L.hasFDerivAt.comp y hf.hasFDerivAt).fderiv]; rfl
  have hpd_Ek (j : Fin 3) (y : Vec3R) :
      partialDerivC j Ek y = (Complex.I * (k₀ : ℂ) * (n j : ℂ)) • Ek y := by
    rw [hEk_eq, hpd_smul _ (ℰ • e) y (differentiableAt_planeWavePhase k₀ n y) j, hpd_phase j y]
    ext k; simp only [Pi.smul_apply, smul_eq_mul, planeWavePhase_apply]; ring
  have hdiv : div3DC Ek x = 0 := by
    have hEk_diff : DifferentiableAt ℝ Ek x := by
      let L : ℂ →L[ℝ] Vec3C :=
        { toFun := fun z ↦ z • (ℰ • e)
          map_add' := fun a b ↦ add_smul a b (ℰ • e)
          map_smul' := fun r a ↦ by ext i; simp [Complex.real_smul]; ring
          cont := continuous_id.smul continuous_const }
      exact L.differentiableAt.comp x (differentiableAt_planeWavePhase k₀ n x)
    rw [div3DC_apply]
    have hterm : ∀ j : Fin 3,
        partialDerivC j (fun y ↦ Ek y j) x =
          Complex.I * (k₀ : ℂ) * planeWavePhase k₀ n x * ℰ * ((n j : ℂ) * e j) := by
      intro j
      rw [partialDerivC_pi_apply hEk_diff j j, hpd_Ek j x]
      simp only [Ek, Pi.smul_apply, smul_eq_mul, planeWavePhase_apply]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hdot : ∑ j : Fin 3, (n j : ℂ) * e j = 0 := by
      simpa [dotProduct, realToComplexVec_apply] using htrans
    rw [hdot, mul_zero]
  have hhelm : (∑ j : Fin 3, partialDerivC j (partialDerivC j Ek) x) +
      ((k₀ : ℂ) ^ 2) • Ek x = 0 := by
    have hpd_Ek_fun (j : Fin 3) :
        partialDerivC j Ek =
          fun y ↦ (Complex.I * (k₀ : ℂ) * (n j : ℂ) * planeWavePhase k₀ n y) • (ℰ • e) := by
      ext y k; rw [hpd_Ek j y]; simp [Ek, planeWavePhase_apply, mul_assoc]
    have h2 (j : Fin 3) :
        partialDerivC j (partialDerivC j Ek) x =
          (-((k₀ : ℂ) ^ 2) * (n j : ℂ) ^ 2) • Ek x := by
      rw [hpd_Ek_fun j, hpd_smul _ (ℰ • e) x
        ((differentiableAt_planeWavePhase k₀ n x).const_mul _) j]
      change partialDerivC j
          (fun y ↦ (Complex.I * (k₀ : ℂ) * (n j : ℂ)) • planeWavePhase k₀ n y) x • (ℰ • e) = _
      rw [partialDerivC_smul_complex _ (differentiableAt_planeWavePhase k₀ n x) j, hpd_phase j x]
      ext k
      dsimp only [Ek]
      simp only [Pi.smul_apply, smul_eq_mul, ← planeWavePhase_apply]
      ring_nf; rw [Complex.I_sq]; ring
    simp_rw [h2, ← Finset.sum_smul, ← Finset.mul_sum]
    have hnC : ∑ j : Fin 3, (n j : ℂ) ^ 2 = 1 := by
      have hc := congrArg (Complex.ofReal) hn
      simpa [dotProduct, Fin.sum_univ_three, sq] using hc
    rw [hnC, mul_one, neg_smul, neg_add_cancel]
  exact ⟨hdiv, hhelm⟩

end Papers.arxiv_2202_08643
