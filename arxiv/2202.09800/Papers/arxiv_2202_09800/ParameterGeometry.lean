module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hojoo Lee, "Marginally trapped surfaces in ${\mathbb{L}}^{4}$ and three Weierstrass
representations", arXiv:2202.09800 (v1), https://arxiv.org/abs/2202.09800. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2202_09800.WeierstrassRepresentations
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Geometric Interpretations of Parabolic, Elliptic, and Hyperbolic Parameters

Formalization of Section 5 of Hojoo Lee, "Marginally trapped surfaces in
${\mathbb{L}}^{4}$ and three Weierstrass representations": one-parameter Lorentz transformations,
Wirtinger equivariance under real linear maps, frame covariance, correspondence theorems, patch
congruences, and Propositions 10, 11, and 12.

## Main declarations

- `Papers.arxiv_2202_09800.parabolicLorentzMatrix`,
  `Papers.arxiv_2202_09800.parabolicLorentzMap`,
  `Papers.arxiv_2202_09800.ellipticLorentzMatrix`,
  `Papers.arxiv_2202_09800.ellipticLorentzMap`,
  `Papers.arxiv_2202_09800.hyperbolicLorentzMatrix`,
  `Papers.arxiv_2202_09800.hyperbolicLorentzMap`: Lorentz matrices, linear maps, determinants,
  `O(2) × O(1, 1)` identifications, and `IsLorentz31Transformation` / `IsLorentz31Isometry`.
- `Papers.arxiv_2202_09800.complexifyLinear`,
  `Papers.arxiv_2202_09800.wirtingerDeriv_linearMap_comp`: complexification and `∂_z X` law.
- `Papers.arxiv_2202_09800.parabolicDeformation_corresponds_secondKind`,
  `Papers.arxiv_2202_09800.parabolicDeformation_patch_congruence`,
  `Papers.arxiv_2202_09800.parabolic_deformation_geometry`,
  `parabolic_deformation_geometry_of_ne`: Proposition 10 and its reciprocal-parameter companion.
- `Papers.arxiv_2202_09800.ellipticDeformation_corresponds_firstKind`,
  `Papers.arxiv_2202_09800.ellipticDeformation_patch_congruence`,
  `Papers.arxiv_2202_09800.elliptic_deformation_geometry`: Proposition 11.
- `Papers.arxiv_2202_09800.hyperbolicDeformation_patch_congruence`,
  `Papers.arxiv_2202_09800.hyperbolic_deformation_geometry`: Proposition 12.
- `Papers.arxiv_2202_09800.parameterGeometry_nonvacuity`: intended-domain non-vacuity witness on
  `Set.univ`.

## Source correspondence

- `main.tex` (`arXiv:2202.09800v1`, Section 5):
  ,  (`P01`--`P07`),  (`P01`--`P05`),
  and  (`P03`--`P06`).
- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09800

open scoped ComplexConjugate Topology
open Complex PseudoEuclidean Set

/-! ### 1. Parabolic, Elliptic, and Hyperbolic Lorentz Transformations -/

section LorentzTransformations

private lemma det_fin_four_row0_e0 (a b c d e f g h k : ℝ) :
    (Matrix.of ![![1, 0, 0, 0], ![0, a, b, c], ![0, d, e, f], ![0, g, h, k]]).det =
      a * e * k - a * f * h - b * d * k + b * f * g + c * d * h - c * e * g := by
  have h1 : Fin.succ (0 : Fin 3) = 1 := rfl
  have h2 : Fin.succ (1 : Fin 3) = 2 := rfl
  have h3 : Fin.succ (2 : Fin 3) = 3 := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, h1, h2, h3]

private lemma det_fin_four_block22 (a b c d : ℝ) :
    (Matrix.of ![![a, b, 0, 0], ![c, d, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]).det =
      a * d - b * c := by
  have hs0 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have hs1 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have hs2 : (3 : Fin 4).succAbove 2 = 2 := rfl
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, hs0, hs1, hs2]; norm_num

/-- Parabolic rotation matrix `L_lam^{parabolic}` in `ℝ_1^4`. -/
noncomputable def parabolicLorentzMatrix (lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, -lam, -lam],
    ![0, lam, 1 - lam ^ 2 / 2, -(lam ^ 2 / 2)], ![0, -lam, lam ^ 2 / 2, 1 + lam ^ 2 / 2]]
/-- Parabolic Lorentz transformation `v ↦ parabolicLorentzMatrix lam *ᵥ v` on `ℝ_1^4`. -/
noncomputable def parabolicLorentzMap (lam : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  (parabolicLorentzMatrix lam).mulVecLin
lemma parabolicLorentzMatrix_def (lam : ℝ) : parabolicLorentzMatrix lam =
    Matrix.of ![![1, 0, 0, 0], ![0, 1, -lam, -lam],
      ![0, lam, 1 - lam ^ 2 / 2, -(lam ^ 2 / 2)], ![0, -lam, lam ^ 2 / 2, 1 + lam ^ 2 / 2]] := by
  rfl
lemma parabolicLorentzMap_def (lam : ℝ) :
    parabolicLorentzMap lam = (parabolicLorentzMatrix lam).mulVecLin := by rfl
@[simp, grind =] lemma parabolicLorentzMap_apply (lam : ℝ) (v : Fin 4 → ℝ) :
    parabolicLorentzMap lam v = ![v 0, v 1 - lam * v 2 - lam * v 3,
      lam * v 1 + (1 - lam ^ 2 / 2) * v 2 - lam ^ 2 / 2 * v 3,
      -lam * v 1 + lam ^ 2 / 2 * v 2 + (1 + lam ^ 2 / 2) * v 3] := by
  ext i; fin_cases i <;>
    simp [parabolicLorentzMap, parabolicLorentzMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] <;> ring
@[simp] lemma parabolicLorentzMap_zero : parabolicLorentzMap 0 = LinearMap.id := by
  ext v i; fin_cases i <;> simp

/-- Additive one-parameter group law for `parabolicLorentzMap`. -/
theorem parabolicLorentzMap_comp_add (lam₁ lam₂ : ℝ) :
    (parabolicLorentzMap lam₁).comp (parabolicLorentzMap lam₂) =
      parabolicLorentzMap (lam₁ + lam₂) := by
  ext v i; fin_cases i <;> simp <;> ring

/-- Determinant of `parabolicLorentzMatrix lam` equals `1`. -/
theorem det_parabolicLorentzMatrix (lam : ℝ) : (parabolicLorentzMatrix lam).det = 1 := by
  rw [parabolicLorentzMatrix_def, det_fin_four_row0_e0]; ring

/-- Every `parabolicLorentzMap lam` is a linear Lorentz transformation of `ℝ_1^4`. -/
theorem isLorentz31Transformation_parabolicLorentzMap (lam : ℝ) :
    IsLorentz31Transformation (parabolicLorentzMap lam) := by
  rw [isLorentz31Transformation_iff_quad]; intro v
  simp only [minkowski31Quad_apply, parabolicLorentzMap_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Every affine parabolic map `x ↦ parabolicLorentzMap lam x + c` is a Lorentz isometry. -/
theorem isLorentz31Isometry_parabolicLorentzMap_add (lam : ℝ) (c : Fin 4 → ℝ) :
    IsLorentz31Isometry (fun x ↦ parabolicLorentzMap lam x + c) :=
  ⟨parabolicLorentzMap lam, c, isLorentz31Transformation_parabolicLorentzMap lam, fun _ ↦ rfl⟩

/-- Elliptic rotation matrix `L_τ^{elliptic}` in `ℝ_1^4`. -/
noncomputable def ellipticLorentzMatrix (τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![Real.cos τ, -Real.sin τ, 0, 0], ![Real.sin τ, Real.cos τ, 0, 0],
    ![0, 0, 1, 0], ![0, 0, 0, 1]]
/-- Elliptic Lorentz transformation `v ↦ ellipticLorentzMatrix τ *ᵥ v` on `ℝ_1^4`. -/
noncomputable def ellipticLorentzMap (τ : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  (ellipticLorentzMatrix τ).mulVecLin
lemma ellipticLorentzMatrix_def (τ : ℝ) : ellipticLorentzMatrix τ =
    Matrix.of ![![Real.cos τ, -Real.sin τ, 0, 0], ![Real.sin τ, Real.cos τ, 0, 0],
      ![0, 0, 1, 0], ![0, 0, 0, 1]] := by rfl
lemma ellipticLorentzMap_def (τ : ℝ) :
    ellipticLorentzMap τ = (ellipticLorentzMatrix τ).mulVecLin := by rfl
@[simp, grind =] lemma ellipticLorentzMap_apply (τ : ℝ) (v : Fin 4 → ℝ) :
    ellipticLorentzMap τ v =
      ![Real.cos τ * v 0 - Real.sin τ * v 1, Real.sin τ * v 0 + Real.cos τ * v 1, v 2, v 3] := by
  ext i; fin_cases i <;>
    simp [ellipticLorentzMap, ellipticLorentzMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring
@[simp] lemma ellipticLorentzMap_zero : ellipticLorentzMap 0 = LinearMap.id := by
  ext v i; fin_cases i <;> simp

/-- Additive one-parameter group law for `ellipticLorentzMap`. -/
theorem ellipticLorentzMap_comp_add (τ₁ τ₂ : ℝ) :
    (ellipticLorentzMap τ₁).comp (ellipticLorentzMap τ₂) = ellipticLorentzMap (τ₁ + τ₂) := by
  ext v i; fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Identification of `ellipticLorentzMap τ` with `blockO2O11RotBoost τ 1 1 1`. -/
theorem ellipticLorentzMap_eq_blockO2O11RotBoost (τ : ℝ) :
    ellipticLorentzMap τ = blockO2O11RotBoost τ 1 1 1 := by
  ext v i; fin_cases i <;> simp

/-- Determinant of `ellipticLorentzMatrix τ` equals `1`. -/
theorem det_ellipticLorentzMatrix (τ : ℝ) : (ellipticLorentzMatrix τ).det = 1 := by
  rw [ellipticLorentzMatrix_def, det_fin_four_block22]; linear_combination Real.cos_sq_add_sin_sq τ

/-- Every `ellipticLorentzMap τ` is a linear Lorentz transformation of `ℝ_1^4`. -/
theorem isLorentz31Transformation_ellipticLorentzMap (τ : ℝ) :
    IsLorentz31Transformation (ellipticLorentzMap τ) := by
  rw [ellipticLorentzMap_eq_blockO2O11RotBoost]
  exact (isBlockO2O11_blockO2O11RotBoost one_ne_zero (by norm_num) (by norm_num)).1

/-- Every affine elliptic map `x ↦ ellipticLorentzMap τ x + c` is a Lorentz isometry. -/
theorem isLorentz31Isometry_ellipticLorentzMap_add (τ : ℝ) (c : Fin 4 → ℝ) :
    IsLorentz31Isometry (fun x ↦ ellipticLorentzMap τ x + c) :=
  ⟨ellipticLorentzMap τ, c, isLorentz31Transformation_ellipticLorentzMap τ, fun _ ↦ rfl⟩

/-- Hyperbolic boost matrix `L_η^{hyperbolic}` in `ℝ_1^4`. -/
noncomputable def hyperbolicLorentzMatrix (η : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0],
    ![0, 0, Real.cosh η, Real.sinh η], ![0, 0, Real.sinh η, Real.cosh η]]
/-- Hyperbolic Lorentz transformation `v ↦ hyperbolicLorentzMatrix η *ᵥ v` on `ℝ_1^4`. -/
noncomputable def hyperbolicLorentzMap (η : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  (hyperbolicLorentzMatrix η).mulVecLin
lemma hyperbolicLorentzMatrix_def (η : ℝ) : hyperbolicLorentzMatrix η =
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0],
      ![0, 0, Real.cosh η, Real.sinh η], ![0, 0, Real.sinh η, Real.cosh η]] := by rfl
lemma hyperbolicLorentzMap_def (η : ℝ) :
    hyperbolicLorentzMap η = (hyperbolicLorentzMatrix η).mulVecLin := by rfl
@[simp, grind =] lemma hyperbolicLorentzMap_apply (η : ℝ) (v : Fin 4 → ℝ) :
    hyperbolicLorentzMap η v = ![v 0, v 1, Real.cosh η * v 2 + Real.sinh η * v 3,
      Real.sinh η * v 2 + Real.cosh η * v 3] := by
  ext i; fin_cases i <;>
    simp [hyperbolicLorentzMap, hyperbolicLorentzMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
@[simp] lemma hyperbolicLorentzMap_zero : hyperbolicLorentzMap 0 = LinearMap.id := by
  ext v i; fin_cases i <;> simp

/-- Additive one-parameter group law for `hyperbolicLorentzMap`. -/
theorem hyperbolicLorentzMap_comp_add (η₁ η₂ : ℝ) :
    (hyperbolicLorentzMap η₁).comp (hyperbolicLorentzMap η₂) = hyperbolicLorentzMap (η₁ + η₂) := by
  ext v i; fin_cases i <;> simp [Real.cosh_add, Real.sinh_add] <;> ring

/-- Identification of `hyperbolicLorentzMap η` with `blockO2O11RotBoost 0 (Real.exp η) 1 1`. -/
theorem hyperbolicLorentzMap_eq_blockO2O11RotBoost (η : ℝ) :
    hyperbolicLorentzMap η = blockO2O11RotBoost 0 (Real.exp η) 1 1 := by
  ext v i; fin_cases i <;> simp [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]

/-- Determinant of `hyperbolicLorentzMatrix η` equals `1`. -/
theorem det_hyperbolicLorentzMatrix (η : ℝ) : (hyperbolicLorentzMatrix η).det = 1 := by
  rw [hyperbolicLorentzMatrix_def, det_fin_four_row0_e0]
  linear_combination Real.cosh_sq_sub_sinh_sq η

/-- Every `hyperbolicLorentzMap η` is a linear Lorentz transformation of `ℝ_1^4`. -/
theorem isLorentz31Transformation_hyperbolicLorentzMap (η : ℝ) :
    IsLorentz31Transformation (hyperbolicLorentzMap η) := by
  rw [hyperbolicLorentzMap_eq_blockO2O11RotBoost]
  exact (isBlockO2O11_blockO2O11RotBoost (Real.exp_ne_zero η) (by norm_num) (by norm_num)).1

/-- Every affine hyperbolic boost `x ↦ hyperbolicLorentzMap η x + c` is a Lorentz isometry. -/
theorem isLorentz31Isometry_hyperbolicLorentzMap_add (η : ℝ) (c : Fin 4 → ℝ) :
    IsLorentz31Isometry (fun x ↦ hyperbolicLorentzMap η x + c) :=
  ⟨hyperbolicLorentzMap η, c, isLorentz31Transformation_hyperbolicLorentzMap η, fun _ ↦ rfl⟩

end LorentzTransformations

/-! ### 2. Complexification and Wirtinger Equivariance -/

section WirtingerEquivariance

/-- Complex-linear extension of a real linear map `(Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)`. -/
def complexifyLinear (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun v i := (L (fun j ↦ (v j).re) i : ℂ) + I * (L (fun j ↦ (v j).im) i : ℂ)
  map_add' u v := by
    ext i
    have h1 : (fun j ↦ (u j + v j).re) = (fun j ↦ (u j).re) + fun j ↦ (v j).re := rfl
    have h2 : (fun j ↦ (u j + v j).im) = (fun j ↦ (u j).im) + fun j ↦ (v j).im := rfl
    simp only [Pi.add_apply, h1, h2, map_add, ofReal_add]; ring
  map_smul' c v := by
    ext i
    have h1 : (fun j ↦ ((c • v) j).re) =
        c.re • (fun j ↦ (v j).re) - c.im • (fun j ↦ (v j).im) := by
      ext j; simp [sub_eq_add_neg]
    have h2 : (fun j ↦ ((c • v) j).im) =
        c.re • (fun j ↦ (v j).im) + c.im • (fun j ↦ (v j).re) := by ext j; simp
    change (L (fun j ↦ ((c • v) j).re) i : ℂ) + I * (L (fun j ↦ ((c • v) j).im) i : ℂ) = _
    rw [h1, h2, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [RingHom.id_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ofReal_sub, ofReal_add, ofReal_mul]
    apply Complex.ext <;> simp

lemma complexifyLinear_def (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (v : Fin 4 → ℂ) :
    complexifyLinear L v =
      fun i ↦ (L (fun j ↦ (v j).re) i : ℂ) + I * (L (fun j ↦ (v j).im) i : ℂ) := by rfl
@[simp, grind =] lemma complexifyLinear_apply (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (v : Fin 4 → ℂ) (i : Fin 4) : complexifyLinear L v i =
      (L (fun j ↦ (v j).re) i : ℂ) + I * (L (fun j ↦ (v j).im) i : ℂ) := by rfl

private lemma complexifyLinear_mulVecLin (A : Matrix (Fin 4) (Fin 4) ℝ)
    (Θ : Fin 4 → ℂ) (i : Fin 4) :
    complexifyLinear A.mulVecLin Θ i = ∑ j : Fin 4, (A i j : ℂ) * Θ j := by
  rw [complexifyLinear_apply]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ofReal_sum, ofReal_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [← Complex.re_add_im (Θ j)]
  ring

private lemma wirtingerDeriv_ofReal_pi_apply {X : ℂ → Fin 4 → ℝ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z) (i : Fin 4) :
    TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 i =
      realWirtingerZ (fun w ↦ X w i) z := by
  have hXC : DifferentiableAt ℝ (fun w j ↦ (X w j : ℂ)) z := differentiableAt_pi.mpr fun j ↦
    Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hX j)
  rw [← wirtingerZ_def, wirtingerZ_pi_apply hXC i, wirtingerZ_ofReal]

/-- Equivariance of the holomorphic Wirtinger derivative `∂_z X` under real linear maps
`L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)`. -/
theorem wirtingerDeriv_linearMap_comp (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    {X : ℂ → Fin 4 → ℝ} {z : ℂ} (hX : DifferentiableAt ℝ X z) :
    TauCeti.wirtingerDeriv (fun w j ↦ (L (X w) j : ℂ)) z 1 =
      complexifyLinear L (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1) := by
  let Lc : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := L.toContinuousLinearMap
  have hY : DifferentiableAt ℝ (fun w ↦ L (X w)) z := Lc.differentiableAt.comp z hX
  have hf : fderiv ℝ (fun w ↦ L (X w)) z = Lc.comp (fderiv ℝ X z) :=
    (Lc.hasFDerivAt.comp z hX.hasFDerivAt).fderiv
  have hre : (fun j ↦ (TauCeti.wirtingerDeriv (fun w k ↦ (X w k : ℂ)) z 1 j).re) =
      (2⁻¹ : ℝ) • fderiv ℝ X z 1 := by
    ext j; simp [(wirtingerDeriv_ofReal_re_im hX j).1, div_eq_inv_mul]
  have him : (fun j ↦ (TauCeti.wirtingerDeriv (fun w k ↦ (X w k : ℂ)) z 1 j).im) =
      (-(2⁻¹ : ℝ)) • fderiv ℝ X z I := by
    ext j; simp [(wirtingerDeriv_ofReal_re_im hX j).2, div_eq_inv_mul]
  ext i; rw [complexifyLinear_apply, hre, him, map_smul, map_smul]
  apply Complex.ext
  · simp [(wirtingerDeriv_ofReal_re_im hY i).1, hf, Lc, div_eq_inv_mul]
  · simp [(wirtingerDeriv_ofReal_re_im hY i).2, hf, Lc, div_eq_inv_mul]

private lemma patch_congruence_of_complexifyLinear {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) {X₀ X₁ : ℂ → Fin 4 → ℝ}
    (hX₀ : DifferentiableOn ℝ X₀ Ω) (hX₁ : DifferentiableOn ℝ X₁ Ω)
    (hderiv : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X₁ w j : ℂ)) z 1 =
      complexifyLinear L (TauCeti.wirtingerDeriv (fun w j ↦ (X₀ w j : ℂ)) z 1)) :
    ∃ c : Fin 4 → ℝ, ∀ z ∈ Ω, X₁ z = L (X₀ z) + c := by
  let Lc : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := L.toContinuousLinearMap
  have hY : DifferentiableOn ℝ (fun w ↦ L (X₀ w)) Ω := Lc.differentiable.comp_differentiableOn hX₀
  refine eq_add_const_pi_of_realWirtingerZ_eq hΩo hΩc hX₁ hY fun z hz i ↦ ?_
  have hX₀z : DifferentiableAt ℝ X₀ z := hX₀.differentiableAt (hΩo.mem_nhds hz)
  have hX₁z : DifferentiableAt ℝ X₁ z := hX₁.differentiableAt (hΩo.mem_nhds hz)
  have hYz : DifferentiableAt ℝ (fun w ↦ L (X₀ w)) z := hY.differentiableAt (hΩo.mem_nhds hz)
  rw [← wirtingerDeriv_ofReal_pi_apply hX₁z i, ← wirtingerDeriv_ofReal_pi_apply hYz i,
    wirtingerDeriv_linearMap_comp L hX₀z, hderiv z hz]

end WirtingerEquivariance

/-! ### 3. Proposition 10: Geometric Meaning of the Parabolic Parameter -/

section ParabolicGeometry

/-- Explicit coordinate action of `complexifyLinear (parabolicLorentzMap lam)` on `ℂ^4`. -/
theorem complexifyLinear_parabolicLorentzMap (lam : ℝ) (Θ : Fin 4 → ℂ) :
    complexifyLinear (parabolicLorentzMap lam) Θ =
      ![Θ 0, Θ 1 - (lam : ℂ) * Θ 2 - (lam : ℂ) * Θ 3,
        (lam : ℂ) * Θ 1 + (1 - (lam : ℂ) ^ 2 / 2) * Θ 2 - (lam : ℂ) ^ 2 / 2 * Θ 3,
        -(lam : ℂ) * Θ 1 + (lam : ℂ) ^ 2 / 2 * Θ 2 + (1 + (lam : ℂ) ^ 2 / 2) * Θ 3] := by
  ext i; rw [parabolicLorentzMap_def, complexifyLinear_mulVecLin]
  fin_cases i <;> simp [parabolicLorentzMatrix, Fin.sum_univ_four] <;> ring

/-- Parabolic Lorentz covariance of the first second-kind frame generator `secondKindV1`. -/
theorem complexifyLinear_parabolicLorentzMap_secondKindV1 (lam : ℝ) (h : ℂ) :
    complexifyLinear (parabolicLorentzMap lam) (secondKindV1 h) =
      secondKindV1 (h + I * (lam : ℂ)) := by
  rw [complexifyLinear_parabolicLorentzMap]; ext i; fin_cases i <;> simp <;> ring

/-- Parabolic Lorentz covariance of the second second-kind frame generator `secondKindV2`. -/
theorem complexifyLinear_parabolicLorentzMap_secondKindV2 (lam : ℝ) (h : ℂ) :
    complexifyLinear (parabolicLorentzMap lam) (secondKindV2 h) =
      secondKindV2 (h + I * (lam : ℂ)) := by
  rw [complexifyLinear_parabolicLorentzMap]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, secondKindV2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons]
  · linear_combination -(lam : ℂ) * I_sq
  · linear_combination -((lam : ℂ) ^ 2 / 2) * I_sq
  · linear_combination ((lam : ℂ) ^ 2 / 2) * I_sq

/-- Combined parabolic Lorentz frame identity on
`m • secondKindV1 h + n • secondKindV2 h`. -/
theorem complexifyLinear_parabolicLorentzMap_secondKindCombo (lam : ℝ) (h m n : ℂ) :
    complexifyLinear (parabolicLorentzMap lam) (m • secondKindV1 h + n • secondKindV2 h) =
      m • secondKindV1 (h + I * (lam : ℂ)) + n • secondKindV2 (h + I * (lam : ℂ)) := by
  rw [map_add, map_smul, map_smul, complexifyLinear_parabolicLorentzMap_secondKindV1,
    complexifyLinear_parabolicLorentzMap_secondKindV2]

/-- Parabolic Lorentz transformation law for `firstKindG1`. -/
theorem complexifyLinear_parabolicLorentzMap_firstKindG1 (lam : ℝ) {g : ℂ} (hg : g ≠ 0)
    (hlam : 1 + I * (lam : ℂ) * g ≠ 0) :
    complexifyLinear (parabolicLorentzMap lam) (firstKindG1 g) =
      firstKindG1 (g / (1 + I * (lam : ℂ) * g)) -
        (I * (lam : ℂ) * (g⁻¹ + I * (lam : ℂ))) • firstKindG2 (g / (1 + I * (lam : ℂ) * g)) := by
  rw [complexifyLinear_parabolicLorentzMap]
  set d := 1 + I * (lam : ℂ) * g
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      firstKindG1_apply, firstKindG2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  · field_simp [hg, hlam]; dsimp [d]; ring
  · field_simp [hg, hlam]; dsimp [d]
    linear_combination (-2 * (lam : ℂ) * g - 2 * I * (lam : ℂ) ^ 2 * g ^ 2) * I_sq
  · field_simp [hg]; linear_combination (-2 * (lam : ℂ) ^ 2 * g) * I_sq
  · field_simp [hg]; linear_combination (2 * (lam : ℂ) ^ 2 * g) * I_sq

/-- Parabolic Lorentz transformation law for `firstKindG2`. -/
theorem complexifyLinear_parabolicLorentzMap_firstKindG2 (lam : ℝ) {g : ℂ}
    (hlam : 1 + I * (lam : ℂ) * g ≠ 0) :
    complexifyLinear (parabolicLorentzMap lam) (firstKindG2 g) =
      (1 + I * (lam : ℂ) * g) • firstKindG2 (g / (1 + I * (lam : ℂ) * g)) := by
  rw [complexifyLinear_parabolicLorentzMap]
  set d := 1 + I * (lam : ℂ) * g
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
      firstKindG2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  · field_simp [hlam]
  · field_simp [hlam]; ring
  · ring
  · ring

/-- Parabolic Lorentz frame identity on `p • firstKindG1 g + q • firstKindG2 g`. -/
theorem complexifyLinear_parabolicLorentzMap_firstKindCombo (lam : ℝ) {g : ℂ} (hg : g ≠ 0)
    (hlam : 1 + I * (lam : ℂ) * g ≠ 0) (p q : ℂ) :
    complexifyLinear (parabolicLorentzMap lam) (p • firstKindG1 g + q • firstKindG2 g) =
      p • firstKindG1 (g / (1 + I * (lam : ℂ) * g)) +
        ((g⁻¹ + I * (lam : ℂ)) * (g * q - I * (lam : ℂ) * p)) •
          firstKindG2 (g / (1 + I * (lam : ℂ) * g)) := by
  rw [map_add, map_smul, map_smul, complexifyLinear_parabolicLorentzMap_firstKindG1 lam hg hlam,
    complexifyLinear_parabolicLorentzMap_firstKindG2 lam hlam, smul_sub, smul_smul, smul_smul,
    sub_eq_add_neg, add_assoc, ← neg_smul, ← add_smul]
  congr 2; field_simp [hg]; ring

/-- Correspondence between the parabolic deformation `(g, P, Q) ↦ (parabolicG lam g, P, Q_lam)` of
first-kind data and `(h, M, N) ↦ (h + i lam, M, N)` of second-kind data via Theorem 1. -/
theorem parabolicDeformation_corresponds_secondKind {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {g : ℂ → ℂ} {P Q Q_lam : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) (lam : ℝ)
    (hlam : ∀ z ∈ Ω, 1 + I * (lam : ℂ) * g z ≠ 0)
    (hQ_lam : ∀ z ∈ Ω, realWirtingerZ Q_lam z =
      ((g z)⁻¹ + I * (lam : ℂ)) *
        (g z * realWirtingerZ Q z - I * (lam : ℂ) * realWirtingerZ P z)) :
    ∃ M : ℂ → ℝ, ContDiffOn ℝ 2 M Ω ∧
      (∀ z ∈ Ω, realWirtingerZ M z = (g z)⁻¹ * realWirtingerZ P z + g z * realWirtingerZ Q z) ∧
      IsWeierstrassSecondKind Ω (fun z ↦ (g z)⁻¹) M (fun z ↦ 2 * P z) ∧
      IsWeierstrassSecondKind Ω (fun z ↦ (g z)⁻¹ + I * (lam : ℂ)) M (fun z ↦ 2 * P z) ∧
      (∀ z ∈ Ω, (parabolicG lam g z)⁻¹ = (g z)⁻¹ + I * (lam : ℂ) ∧
        realWirtingerZ M z = (parabolicG lam g z)⁻¹ * realWirtingerZ P z +
          parabolicG lam g z * realWirtingerZ Q_lam z ∧
        realWirtingerZ Q_lam z = ((g z)⁻¹ + I * (lam : ℂ)) * realWirtingerZ M z -
          ((g z)⁻¹ + I * (lam : ℂ)) ^ 2 / 2 * realWirtingerZ (fun w ↦ 2 * P w) z) := by
  obtain ⟨M, hM, hMz, hw2, -⟩ := exists_secondKind_of_firstKind hΩo hΩs hw
  have hhlam : ∀ z ∈ Ω, (g z)⁻¹ + I * (lam : ℂ) ≠ 0 := fun z hz ↦ by
    rw [← inv_parabolicG lam (hw.g_ne_zero hz), parabolicG_apply]
    exact inv_ne_zero (div_ne_zero (hw.g_ne_zero hz) (hlam z hz))
  refine ⟨M, hM, hMz, hw2, isWeierstrassSecondKind_add_I_mul hw2 lam hhlam, fun z hz ↦ ?_⟩
  have hgz0 : g z ≠ 0 := hw.g_ne_zero hz
  have hinv := inv_parabolicG lam hgz0
  have hPz : realWirtingerZ (fun w ↦ 2 * P w) z = 2 * realWirtingerZ P z := by
    rw [realWirtingerZ_const_mul, ofReal_ofNat]
  refine ⟨hinv, ?_, ?_⟩
  · have hlamz := hlam z hz
    rw [hMz z hz, hQ_lam z hz, hinv, parabolicG_apply]
    set d := 1 + I * (lam : ℂ) * g z
    field_simp [hlamz, hgz0]; dsimp [d]; ring
  · rw [hQ_lam z hz, hMz z hz, hPz]; field_simp [hgz0]; ring

/-- Patch-level congruence for the parabolic deformation on any preconnected open domain `Ω`. -/
theorem parabolicDeformation_patch_congruence {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {g : ℂ → ℂ} {P Q Q_lam : ℂ → ℝ} {X₀ X_lam : ℂ → Fin 4 → ℝ}
    (hg0 : ∀ z ∈ Ω, g z ≠ 0) (lam : ℝ) (hlam : ∀ z ∈ Ω, 1 + I * (lam : ℂ) * g z ≠ 0)
    (hQ_lam : ∀ z ∈ Ω, realWirtingerZ Q_lam z =
      ((g z)⁻¹ + I * (lam : ℂ)) *
        (g z * realWirtingerZ Q z - I * (lam : ℂ) * realWirtingerZ P z))
    (hX₀ : DifferentiableOn ℝ X₀ Ω) (hX_lam : DifferentiableOn ℝ X_lam Ω)
    (hX₀z : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X₀ w j : ℂ)) z 1 =
      realWirtingerZ P z • firstKindG1 (g z) + realWirtingerZ Q z • firstKindG2 (g z))
    (hX_lam_z : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X_lam w j : ℂ)) z 1 =
      realWirtingerZ P z • firstKindG1 (parabolicG lam g z) +
        realWirtingerZ Q_lam z • firstKindG2 (parabolicG lam g z)) :
    ∃ c : Fin 4 → ℝ, ∀ z ∈ Ω, X_lam z = parabolicLorentzMap lam (X₀ z) + c := by
  refine patch_congruence_of_complexifyLinear hΩo hΩc (parabolicLorentzMap lam) hX₀ hX_lam
    fun z hz ↦ ?_
  rw [hX₀z z hz, hX_lam_z z hz,
    complexifyLinear_parabolicLorentzMap_firstKindCombo lam (hg0 z hz) (hlam z hz),
    ← parabolicG_apply, ← hQ_lam z hz]

/-- **Proposition 10:** Geometric meaning of the parabolic parameter `lam`.
Establishes `C^2` deformed first-kind data `(parabolicG lam g, P, Q_lam)` and affine parabolic
Lorentz congruence `X_lam = parabolicLorentzMap lam (X₀) + c` on `Ω`. -/
theorem parabolic_deformation_geometry {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) (lam : ℝ)
    (hlam : ∀ z ∈ Ω, 1 + I * (lam : ℂ) * g z ≠ 0) :
    ∃ Q_lam : ℂ → ℝ, ContDiffOn ℝ 2 Q_lam Ω ∧
      (∀ z ∈ Ω, realWirtingerZ Q_lam z = ((g z)⁻¹ + I * (lam : ℂ)) *
        (g z * realWirtingerZ Q z - I * (lam : ℂ) * realWirtingerZ P z)) ∧
      IsWeierstrassFirstKind Ω (parabolicG lam g) P Q_lam ∧
      ∃ X₀ X_lam : ℂ → Fin 4 → ℝ,
        ContDiffOn ℝ 2 X₀ Ω ∧ IsConformalSpacelikeOn minkowski31Sign Ω X₀ ∧
        IsMarginallyTrappedOn minkowski31Sign Ω X₀ ∧
        (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X₀ w j : ℂ)) z 1 =
          realWirtingerZ P z • firstKindG1 (g z) + realWirtingerZ Q z • firstKindG2 (g z)) ∧
        ContDiffOn ℝ 2 X_lam Ω ∧ IsConformalSpacelikeOn minkowski31Sign Ω X_lam ∧
        IsMarginallyTrappedOn minkowski31Sign Ω X_lam ∧
        (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X_lam w j : ℂ)) z 1 =
          realWirtingerZ P z • firstKindG1 (parabolicG lam g z) +
            realWirtingerZ Q_lam z • firstKindG2 (parabolicG lam g z)) ∧
        ∃ c : Fin 4 → ℝ, (∀ z ∈ Ω, X_lam z = parabolicLorentzMap lam (X₀ z) + c) ∧
          IsLorentz31Isometry (fun x ↦ parabolicLorentzMap lam x + c) := by
  obtain ⟨Q_lam, hQ_lam, hQ_lam_z, hw_lam, -⟩ :=
    exists_parabolicDeformation_firstKind hΩo hΩs hw lam hlam
  obtain ⟨X₀, hX₀, hconf₀, hmt₀, hX₀z, -, -, -, -, -, -⟩ :=
    exists_marginallyTrapped_firstKind hΩo hΩs hw
  obtain ⟨X_lam, hX_lam, hconf_lam, hmt_lam, hX_lam_z, -, -, -, -, -, -⟩ :=
    exists_marginallyTrapped_firstKind hΩo hΩs hw_lam
  have hΩc : IsPreconnected Ω := hΩs.isPathConnected.isConnected.isPreconnected
  obtain ⟨c, hc⟩ := parabolicDeformation_patch_congruence hΩo hΩc (fun _ hz ↦ hw.g_ne_zero hz)
    lam hlam hQ_lam_z (hX₀.differentiableOn (by decide)) (hX_lam.differentiableOn (by decide))
    hX₀z hX_lam_z
  exact ⟨Q_lam, hQ_lam, hQ_lam_z, hw_lam, X₀, X_lam, hX₀, hconf₀, hmt₀, hX₀z,
    hX_lam, hconf_lam, hmt_lam, hX_lam_z, c, hc, isLorentz31Isometry_parabolicLorentzMap_add lam c⟩

/-- **Proposition 10 (, reciprocal-parameter form):** companion to
`parabolic_deformation_geometry` taking the literal parameter condition `g(z) ≠ -1 / (i lam)` on
`Ω` for any `lam : ℝ` (including `lam = 0` via `/ 0 = 0`). -/
theorem parabolic_deformation_geometry_of_ne {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) (lam : ℝ)
    (hlam : ∀ z ∈ Ω, g z ≠ -1 / (I * (lam : ℂ))) :
    ∃ Q_lam : ℂ → ℝ, ContDiffOn ℝ 2 Q_lam Ω ∧
      (∀ z ∈ Ω, realWirtingerZ Q_lam z = ((g z)⁻¹ + I * (lam : ℂ)) *
        (g z * realWirtingerZ Q z - I * (lam : ℂ) * realWirtingerZ P z)) ∧
      IsWeierstrassFirstKind Ω (parabolicG lam g) P Q_lam ∧
      ∃ X₀ X_lam : ℂ → Fin 4 → ℝ,
        ContDiffOn ℝ 2 X₀ Ω ∧ IsConformalSpacelikeOn minkowski31Sign Ω X₀ ∧
        IsMarginallyTrappedOn minkowski31Sign Ω X₀ ∧
        (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X₀ w j : ℂ)) z 1 =
          realWirtingerZ P z • firstKindG1 (g z) + realWirtingerZ Q z • firstKindG2 (g z)) ∧
        ContDiffOn ℝ 2 X_lam Ω ∧ IsConformalSpacelikeOn minkowski31Sign Ω X_lam ∧
        IsMarginallyTrappedOn minkowski31Sign Ω X_lam ∧
        (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X_lam w j : ℂ)) z 1 =
          realWirtingerZ P z • firstKindG1 (parabolicG lam g z) +
            realWirtingerZ Q_lam z • firstKindG2 (parabolicG lam g z)) ∧
        ∃ c : Fin 4 → ℝ, (∀ z ∈ Ω, X_lam z = parabolicLorentzMap lam (X₀ z) + c) ∧
          IsLorentz31Isometry (fun x ↦ parabolicLorentzMap lam x + c) :=
  parabolic_deformation_geometry hΩo hΩs hw lam ((hw.one_add_I_mul_ne_zero_iff lam).mpr hlam)

end ParabolicGeometry

/-! ### 4. Proposition 11: Geometric Meaning of the Elliptic Parameter -/

section EllipticGeometry

private lemma exp_I_mul_real (τ : ℝ) :
    Complex.exp (I * (τ : ℂ)) = (Real.cos τ : ℂ) + I * (Real.sin τ : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ofReal_cos, ofReal_sin]; ring

private lemma exp_neg_I_mul_real (τ : ℝ) :
    Complex.exp (-I * (τ : ℂ)) = (Real.cos τ : ℂ) - I * (Real.sin τ : ℂ) := by
  rw [show (-I * (τ : ℂ)) = ((-τ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_I_mul_cancel (τ : ℝ) :
    Complex.exp (I * (τ : ℂ)) * Complex.exp (-I * (τ : ℂ)) = 1 := by
  rw [← Complex.exp_add, show I * (τ : ℂ) + -I * (τ : ℂ) = 0 by ring, Complex.exp_zero]

/-- Explicit coordinate action of `complexifyLinear (ellipticLorentzMap τ)` on `ℂ^4`. -/
theorem complexifyLinear_ellipticLorentzMap (τ : ℝ) (Θ : Fin 4 → ℂ) :
    complexifyLinear (ellipticLorentzMap τ) Θ =
      ![(Real.cos τ : ℂ) * Θ 0 - (Real.sin τ : ℂ) * Θ 1,
        (Real.sin τ : ℂ) * Θ 0 + (Real.cos τ : ℂ) * Θ 1, Θ 2, Θ 3] := by
  ext i; rw [ellipticLorentzMap_def, complexifyLinear_mulVecLin]
  fin_cases i <;> simp [ellipticLorentzMatrix, Fin.sum_univ_four, sub_eq_add_neg]

/-- Elliptic Lorentz covariance of the first-kind generator `firstKindG1`. -/
theorem complexifyLinear_ellipticLorentzMap_firstKindG1 (τ : ℝ) (g : ℂ) :
    complexifyLinear (ellipticLorentzMap τ) (firstKindG1 g) =
      firstKindG1 (Complex.exp (I * (τ : ℂ)) * g) := by
  have hinv : (Complex.exp (I * (τ : ℂ)) * g)⁻¹ = Complex.exp (-I * (τ : ℂ)) * g⁻¹ := by
    rw [mul_inv, ← Complex.exp_neg, neg_mul, mul_comm]
  rw [complexifyLinear_ellipticLorentzMap]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, firstKindG1_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv]
  · rw [hinv, exp_neg_I_mul_real]; ring
  · rw [hinv, exp_neg_I_mul_real]; linear_combination (Real.sin τ : ℂ) * g⁻¹ * I_sq

/-- Elliptic Lorentz covariance of the first-kind generator `firstKindG2`. -/
theorem complexifyLinear_ellipticLorentzMap_firstKindG2 (τ : ℝ) (g : ℂ) :
    complexifyLinear (ellipticLorentzMap τ) (firstKindG2 g) =
      firstKindG2 (Complex.exp (I * (τ : ℂ)) * g) := by
  rw [complexifyLinear_ellipticLorentzMap]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, firstKindG2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons]
  · rw [exp_I_mul_real]; ring
  · rw [exp_I_mul_real]; linear_combination (Real.sin τ : ℂ) * g * I_sq

/-- Combined elliptic Lorentz frame identity on
`p • firstKindG1 g + q • firstKindG2 g`. -/
theorem complexifyLinear_ellipticLorentzMap_firstKindCombo (τ : ℝ) (g p q : ℂ) :
    complexifyLinear (ellipticLorentzMap τ) (p • firstKindG1 g + q • firstKindG2 g) =
      p • firstKindG1 (Complex.exp (I * (τ : ℂ)) * g) +
        q • firstKindG2 (Complex.exp (I * (τ : ℂ)) * g) := by
  rw [map_add, map_smul, map_smul, complexifyLinear_ellipticLorentzMap_firstKindG1,
    complexifyLinear_ellipticLorentzMap_firstKindG2]

/-- Elliptic Lorentz covariance of the second-kind generator `secondKindV1`. -/
theorem complexifyLinear_ellipticLorentzMap_secondKindV1 (τ : ℝ) (h : ℂ) :
    complexifyLinear (ellipticLorentzMap τ) (secondKindV1 h) =
      Complex.exp (I * (τ : ℂ)) • secondKindV1 (Complex.exp (-I * (τ : ℂ)) * h) := by
  have h1 := exp_I_mul_cancel τ
  rw [complexifyLinear_ellipticLorentzMap]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
      secondKindV1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  · rw [exp_I_mul_real]; ring
  · rw [exp_I_mul_real]; linear_combination (Real.sin τ : ℂ) * I_sq
  · linear_combination h * h1
  · linear_combination -h * h1

/-- Elliptic Lorentz transformation law for the second-kind generator `secondKindV2`. -/
theorem complexifyLinear_ellipticLorentzMap_secondKindV2 (τ : ℝ) (h : ℂ) :
    complexifyLinear (ellipticLorentzMap τ) (secondKindV2 h) =
      -((Complex.exp (I * (τ : ℂ)) - Complex.exp (-I * (τ : ℂ))) / 2 * h) •
          secondKindV1 (Complex.exp (-I * (τ : ℂ)) * h) +
        secondKindV2 (Complex.exp (-I * (τ : ℂ)) * h) := by
  have h1 := exp_I_mul_cancel τ
  rw [complexifyLinear_ellipticLorentzMap]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, secondKindV1_apply, secondKindV2_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons]
  · rw [exp_I_mul_real, exp_neg_I_mul_real]; ring
  · rw [exp_I_mul_real, exp_neg_I_mul_real]; ring
  · linear_combination -(h ^ 2 / 2) * h1
  · linear_combination (h ^ 2 / 2) * h1

/-- Combined elliptic Lorentz frame identity on `m • secondKindV1 h + n • secondKindV2 h`. -/
theorem complexifyLinear_ellipticLorentzMap_secondKindCombo (τ : ℝ) (h m n : ℂ) :
    complexifyLinear (ellipticLorentzMap τ) (m • secondKindV1 h + n • secondKindV2 h) =
      (Complex.exp (I * (τ : ℂ)) * m -
          (Complex.exp (I * (τ : ℂ)) - Complex.exp (-I * (τ : ℂ))) / 2 * h * n) •
          secondKindV1 (Complex.exp (-I * (τ : ℂ)) * h) +
        n • secondKindV2 (Complex.exp (-I * (τ : ℂ)) * h) := by
  rw [map_add, map_smul, map_smul, complexifyLinear_ellipticLorentzMap_secondKindV1,
    complexifyLinear_ellipticLorentzMap_secondKindV2, smul_add, smul_smul, smul_smul,
    ← add_assoc, ← add_smul]
  congr 2; ring

/-- Correspondence between the elliptic deformation `(h, M, N) ↦ (ellipticH τ h, M_τ, N)` of
second-kind data and `(g, P, Q) ↦ (e^{i τ} g, P, Q)` of first-kind data via Theorem 2. -/
theorem ellipticDeformation_corresponds_firstKind {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {h : ℂ → ℂ} {M N M_τ : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) (τ : ℝ)
    (hM_τ : ∀ z ∈ Ω, realWirtingerZ M_τ z = Complex.exp (I * (τ : ℂ)) * realWirtingerZ M z -
      (Complex.exp (I * (τ : ℂ)) - Complex.exp (-I * (τ : ℂ))) / 2 * h z * realWirtingerZ N z) :
    ∃ Q : ℂ → ℝ, ContDiffOn ℝ 2 Q Ω ∧
      (∀ z ∈ Ω, realWirtingerZ Q z = h z * realWirtingerZ M z - h z ^ 2 / 2 * realWirtingerZ N z) ∧
      IsWeierstrassFirstKind Ω (fun z ↦ (h z)⁻¹) (fun z ↦ N z / 2) Q ∧
      IsWeierstrassFirstKind Ω (fun z ↦ Complex.exp (I * (τ : ℂ)) * (h z)⁻¹)
        (fun z ↦ N z / 2) Q ∧
      (∀ z ∈ Ω, (ellipticH τ h z)⁻¹ = Complex.exp (I * (τ : ℂ)) * (h z)⁻¹ ∧
        realWirtingerZ Q z =
          ellipticH τ h z * realWirtingerZ M_τ z - ellipticH τ h z ^ 2 / 2 * realWirtingerZ N z ∧
        realWirtingerZ M_τ z = ellipticH τ h z * realWirtingerZ (fun w ↦ N w / 2) z +
          (ellipticH τ h z)⁻¹ * realWirtingerZ Q z) := by
  obtain ⟨Q, hQ, hQz, hw1, -⟩ := exists_firstKind_of_secondKind hΩo hΩs hw
  have h1 := exp_I_mul_cancel τ
  refine ⟨Q, hQ, hQz, hw1, isWeierstrassFirstKind_exp_I_mul hw1 τ, fun z hz ↦ ?_⟩
  have hinv : (ellipticH τ h z)⁻¹ = Complex.exp (I * (τ : ℂ)) * (h z)⁻¹ := by
    rw [ellipticH_apply, mul_inv, ← Complex.exp_neg, neg_mul, neg_neg, mul_comm]
  have hPz : realWirtingerZ (fun w ↦ N w / 2) z = realWirtingerZ N z / 2 := by
    rw [realWirtingerZ_div_const, ofReal_ofNat]
  have hhz0 : h z ≠ 0 := hw.h_ne_zero hz
  refine ⟨hinv, ?_, ?_⟩
  · rw [hQz z hz, hM_τ z hz, ellipticH_apply]
    linear_combination -(h z * realWirtingerZ M z - h z ^ 2 * realWirtingerZ N z / 2) * h1
  · rw [hM_τ z hz, hPz, hinv, ellipticH_apply, hQz z hz]; field_simp [hhz0]; ring

/-- Patch-level congruence for the elliptic deformation on any preconnected open domain `Ω`. -/
theorem ellipticDeformation_patch_congruence {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {h : ℂ → ℂ} {M N M_τ : ℂ → ℝ} {X₀ X_τ : ℂ → Fin 4 → ℝ} (τ : ℝ)
    (hM_τ : ∀ z ∈ Ω, realWirtingerZ M_τ z = Complex.exp (I * (τ : ℂ)) * realWirtingerZ M z -
      (Complex.exp (I * (τ : ℂ)) - Complex.exp (-I * (τ : ℂ))) / 2 * h z * realWirtingerZ N z)
    (hX₀ : DifferentiableOn ℝ X₀ Ω) (hX_τ : DifferentiableOn ℝ X_τ Ω)
    (hX₀z : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X₀ w j : ℂ)) z 1 =
      realWirtingerZ M z • secondKindV1 (h z) + realWirtingerZ N z • secondKindV2 (h z))
    (hX_τ_z : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X_τ w j : ℂ)) z 1 =
      realWirtingerZ M_τ z • secondKindV1 (ellipticH τ h z) +
        realWirtingerZ N z • secondKindV2 (ellipticH τ h z)) :
    ∃ c : Fin 4 → ℝ, ∀ z ∈ Ω, X_τ z = ellipticLorentzMap τ (X₀ z) + c := by
  refine patch_congruence_of_complexifyLinear hΩo hΩc (ellipticLorentzMap τ) hX₀ hX_τ
    fun z hz ↦ ?_
  rw [hX₀z z hz, hX_τ_z z hz, complexifyLinear_ellipticLorentzMap_secondKindCombo,
    ← ellipticH_apply, ← hM_τ z hz]

/-- **Proposition 11: Geometric meaning of the elliptic parameter `τ`.** -/
theorem elliptic_deformation_geometry {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {h : ℂ → ℂ} {M N : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) (τ : ℝ) :
    ∃ M_τ : ℂ → ℝ, ContDiffOn ℝ 2 M_τ Ω ∧
      (∀ z ∈ Ω, realWirtingerZ M_τ z = Complex.exp (I * (τ : ℂ)) * realWirtingerZ M z -
        (Complex.exp (I * (τ : ℂ)) - Complex.exp (-I * (τ : ℂ))) / 2 * h z * realWirtingerZ N z) ∧
      IsWeierstrassSecondKind Ω (ellipticH τ h) M_τ N ∧
      ∃ X₀ X_τ : ℂ → Fin 4 → ℝ,
        ContDiffOn ℝ 2 X₀ Ω ∧ IsConformalSpacelikeOn minkowski31Sign Ω X₀ ∧
        IsMarginallyTrappedOn minkowski31Sign Ω X₀ ∧
        (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X₀ w j : ℂ)) z 1 =
          realWirtingerZ M z • secondKindV1 (h z) + realWirtingerZ N z • secondKindV2 (h z)) ∧
        ContDiffOn ℝ 2 X_τ Ω ∧ IsConformalSpacelikeOn minkowski31Sign Ω X_τ ∧
        IsMarginallyTrappedOn minkowski31Sign Ω X_τ ∧
        (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X_τ w j : ℂ)) z 1 =
          realWirtingerZ M_τ z • secondKindV1 (ellipticH τ h z) +
            realWirtingerZ N z • secondKindV2 (ellipticH τ h z)) ∧
        ∃ c : Fin 4 → ℝ, (∀ z ∈ Ω, X_τ z = ellipticLorentzMap τ (X₀ z) + c) ∧
          IsLorentz31Isometry (fun x ↦ ellipticLorentzMap τ x + c) := by
  obtain ⟨M_τ, hM_τ, hM_τ_z, hw_τ, -⟩ := exists_ellipticDeformation_secondKind hΩo hΩs hw τ
  obtain ⟨X₀, hX₀, hconf₀, hmt₀, hX₀z, -, -, -, -⟩ :=
    exists_marginallyTrapped_secondKind hΩo hΩs hw
  obtain ⟨X_τ, hX_τ, hconf_τ, hmt_τ, hX_τ_z, -, -, -, -⟩ :=
    exists_marginallyTrapped_secondKind hΩo hΩs hw_τ
  have hΩc : IsPreconnected Ω := hΩs.isPathConnected.isConnected.isPreconnected
  obtain ⟨c, hc⟩ := ellipticDeformation_patch_congruence hΩo hΩc τ hM_τ_z
    (hX₀.differentiableOn (by decide)) (hX_τ.differentiableOn (by decide)) hX₀z hX_τ_z
  exact ⟨M_τ, hM_τ, hM_τ_z, hw_τ, X₀, X_τ, hX₀, hconf₀, hmt₀, hX₀z,
    hX_τ, hconf_τ, hmt_τ, hX_τ_z, c, hc, isLorentz31Isometry_ellipticLorentzMap_add τ c⟩

end EllipticGeometry

/-! ### 5. Proposition 12: Geometric Meaning of the Hyperbolic Parameter -/

section HyperbolicGeometry

/-- Explicit coordinate action of `complexifyLinear (hyperbolicLorentzMap η)` on `ℂ^4`. -/
theorem complexifyLinear_hyperbolicLorentzMap (η : ℝ) (Θ : Fin 4 → ℂ) :
    complexifyLinear (hyperbolicLorentzMap η) Θ =
      ![Θ 0, Θ 1, (Real.cosh η : ℂ) * Θ 2 + (Real.sinh η : ℂ) * Θ 3,
        (Real.sinh η : ℂ) * Θ 2 + (Real.cosh η : ℂ) * Θ 3] := by
  ext i; rw [hyperbolicLorentzMap_def, complexifyLinear_mulVecLin]
  fin_cases i <;> simp [hyperbolicLorentzMatrix, Fin.sum_univ_four]

/-- Hyperbolic Lorentz covariance of the first-kind generator `firstKindG1`. -/
theorem complexifyLinear_hyperbolicLorentzMap_firstKindG1 (η : ℝ) (g : ℂ) :
    complexifyLinear (hyperbolicLorentzMap η) (firstKindG1 g) =
      (Real.exp η : ℂ) • firstKindG1 ((Real.exp η : ℂ) * g) := by
  have hexp0 : (Real.exp η : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_ne_zero η)
  have hadd : (Real.cosh η : ℂ) + (Real.sinh η : ℂ) = (Real.exp η : ℂ) := by
    exact_mod_cast Real.cosh_add_sinh η
  rw [complexifyLinear_hyperbolicLorentzMap]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
      firstKindG1_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, div_eq_mul_inv, mul_inv, mul_one]
  · rw [← mul_assoc, mul_inv_cancel₀ hexp0, one_mul]
  · calc I * g⁻¹ = I * g⁻¹ * ((Real.exp η : ℂ) * (Real.exp η : ℂ)⁻¹) := by
          rw [mul_inv_cancel₀ hexp0, mul_one]
      _ = _ := by ring
  · exact hadd
  · rw [add_comm]; exact hadd

/-- Hyperbolic Lorentz covariance of the first-kind generator `firstKindG2`. -/
theorem complexifyLinear_hyperbolicLorentzMap_firstKindG2 (η : ℝ) (g : ℂ) :
    complexifyLinear (hyperbolicLorentzMap η) (firstKindG2 g) =
      (Real.exp (-η) : ℂ) • firstKindG2 ((Real.exp η : ℂ) * g) := by
  have h1 : (Real.exp (-η) : ℂ) * (Real.exp η : ℂ) = 1 := by
    rw [← ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ofReal_one]
  have hsub : (Real.cosh η : ℂ) - (Real.sinh η : ℂ) = (Real.exp (-η) : ℂ) := by
    exact_mod_cast Real.cosh_sub_sinh η
  rw [complexifyLinear_hyperbolicLorentzMap]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
      firstKindG2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_one]
  · rw [← mul_assoc, h1, one_mul]
  · linear_combination (I * g) * h1
  · linear_combination -hsub
  · linear_combination hsub

/-- Combined hyperbolic Lorentz frame identity on
`p • firstKindG1 g + q • firstKindG2 g`. -/
theorem complexifyLinear_hyperbolicLorentzMap_firstKindCombo (η : ℝ) (g p q : ℂ) :
    complexifyLinear (hyperbolicLorentzMap η) (p • firstKindG1 g + q • firstKindG2 g) =
      ((Real.exp η : ℂ) * p) • firstKindG1 ((Real.exp η : ℂ) * g) +
        ((Real.exp (-η) : ℂ) * q) • firstKindG2 ((Real.exp η : ℂ) * g) := by
  rw [map_add, map_smul, map_smul, complexifyLinear_hyperbolicLorentzMap_firstKindG1,
    complexifyLinear_hyperbolicLorentzMap_firstKindG2, smul_smul, smul_smul,
    mul_comm p, mul_comm q]

/-- Patch-level congruence for the hyperbolic deformation on any preconnected open domain `Ω`. -/
theorem hyperbolicDeformation_patch_congruence {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {g : ℂ → ℂ} {P Q : ℂ → ℝ} {X₀ X_η : ℂ → Fin 4 → ℝ} (η : ℝ)
    (hX₀ : DifferentiableOn ℝ X₀ Ω) (hX_η : DifferentiableOn ℝ X_η Ω)
    (hX₀z : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X₀ w j : ℂ)) z 1 =
      realWirtingerZ P z • firstKindG1 (g z) + realWirtingerZ Q z • firstKindG2 (g z))
    (hX_η_z : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X_η w j : ℂ)) z 1 =
      realWirtingerZ (hyperbolicP η P) z • firstKindG1 (hyperbolicG η g z) +
        realWirtingerZ (hyperbolicQ η Q) z • firstKindG2 (hyperbolicG η g z)) :
    ∃ c : Fin 4 → ℝ, ∀ z ∈ Ω, X_η z = hyperbolicLorentzMap η (X₀ z) + c := by
  refine patch_congruence_of_complexifyLinear hΩo hΩc (hyperbolicLorentzMap η) hX₀ hX_η
    fun z hz ↦ ?_
  rw [hX₀z z hz, hX_η_z z hz, complexifyLinear_hyperbolicLorentzMap_firstKindCombo,
    hyperbolicG_apply, hyperbolicP_def, hyperbolicQ_def,
    realWirtingerZ_const_mul, realWirtingerZ_const_mul]

/-- **Proposition 12:** Geometric meaning of the hyperbolic parameter `η`.
Establishes deformed first-kind data `(hyperbolicG η g, hyperbolicP η P, hyperbolicQ η Q)` and
affine hyperbolic boost congruence `X_η = hyperbolicLorentzMap η (X₀) + c` on `Ω`. -/
theorem hyperbolic_deformation_geometry {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) (η : ℝ) :
    IsWeierstrassFirstKind Ω (hyperbolicG η g) (hyperbolicP η P) (hyperbolicQ η Q) ∧
      ∃ X₀ X_η : ℂ → Fin 4 → ℝ,
        ContDiffOn ℝ 2 X₀ Ω ∧ IsConformalSpacelikeOn minkowski31Sign Ω X₀ ∧
        IsMarginallyTrappedOn minkowski31Sign Ω X₀ ∧
        (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X₀ w j : ℂ)) z 1 =
          realWirtingerZ P z • firstKindG1 (g z) + realWirtingerZ Q z • firstKindG2 (g z)) ∧
        ContDiffOn ℝ 2 X_η Ω ∧ IsConformalSpacelikeOn minkowski31Sign Ω X_η ∧
        IsMarginallyTrappedOn minkowski31Sign Ω X_η ∧
        (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X_η w j : ℂ)) z 1 =
          realWirtingerZ (hyperbolicP η P) z • firstKindG1 (hyperbolicG η g z) +
            realWirtingerZ (hyperbolicQ η Q) z • firstKindG2 (hyperbolicG η g z)) ∧
        ∃ c : Fin 4 → ℝ, (∀ z ∈ Ω, X_η z = hyperbolicLorentzMap η (X₀ z) + c) ∧
          IsLorentz31Isometry (fun x ↦ hyperbolicLorentzMap η x + c) := by
  have hw_η := isWeierstrassFirstKind_hyperbolicDeformation hw η
  obtain ⟨X₀, hX₀, hconf₀, hmt₀, hX₀z, -, -, -, -, -, -⟩ :=
    exists_marginallyTrapped_firstKind hΩo hΩs hw
  obtain ⟨X_η, hX_η, hconf_η, hmt_η, hX_η_z, -, -, -, -, -, -⟩ :=
    exists_marginallyTrapped_firstKind hΩo hΩs hw_η
  have hΩc : IsPreconnected Ω := hΩs.isPathConnected.isConnected.isPreconnected
  obtain ⟨c, hc⟩ := hyperbolicDeformation_patch_congruence hΩo hΩc η
    (hX₀.differentiableOn (by decide)) (hX_η.differentiableOn (by decide)) hX₀z hX_η_z
  exact ⟨hw_η, X₀, X_η, hX₀, hconf₀, hmt₀, hX₀z, hX_η, hconf_η, hmt_η, hX_η_z,
    c, hc, isLorentz31Isometry_hyperbolicLorentzMap_add η c⟩

end HyperbolicGeometry

/-! ### 6. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Intended-domain non-vacuity witness on `Ω = Set.univ`:** instantiates
`parabolic_deformation_geometry` (`lam = 1`), `parabolic_deformation_geometry_of_ne` (`lam = 1`),
`elliptic_deformation_geometry` (`τ = Real.pi / 4`), and `hyperbolic_deformation_geometry`
(`η = 1`) on `Set.univ ⊆ ℂ` using the explicit Weierstrass triples from
`integrableSystems_nonvacuity`. -/
theorem parameterGeometry_nonvacuity :
    (∃ (g : ℂ → ℂ) (P Q Q_lam : ℂ → ℝ) (X₀ X_lam : ℂ → Fin 4 → ℝ) (c : Fin 4 → ℝ),
      IsWeierstrassFirstKind Set.univ g P Q ∧
      IsWeierstrassFirstKind Set.univ (parabolicG 1 g) P Q_lam ∧
      IsConformalSpacelikeOn minkowski31Sign Set.univ X₀ ∧
      IsMarginallyTrappedOn minkowski31Sign Set.univ X₀ ∧
      IsConformalSpacelikeOn minkowski31Sign Set.univ X_lam ∧
      IsMarginallyTrappedOn minkowski31Sign Set.univ X_lam ∧
      (∀ z ∈ (Set.univ : Set ℂ), X_lam z = parabolicLorentzMap 1 (X₀ z) + c) ∧
      IsLorentz31Isometry (fun x ↦ parabolicLorentzMap 1 x + c)) ∧
    (∃ (g : ℂ → ℂ) (P Q Q_lam : ℂ → ℝ) (X₀ X_lam : ℂ → Fin 4 → ℝ) (c : Fin 4 → ℝ),
      IsWeierstrassFirstKind Set.univ g P Q ∧
      (∀ z ∈ (Set.univ : Set ℂ), g z ≠ -1 / (I * (1 : ℝ))) ∧
      IsWeierstrassFirstKind Set.univ (parabolicG 1 g) P Q_lam ∧
      IsConformalSpacelikeOn minkowski31Sign Set.univ X₀ ∧
      IsMarginallyTrappedOn minkowski31Sign Set.univ X₀ ∧
      IsConformalSpacelikeOn minkowski31Sign Set.univ X_lam ∧
      IsMarginallyTrappedOn minkowski31Sign Set.univ X_lam ∧
      (∀ z ∈ (Set.univ : Set ℂ), X_lam z = parabolicLorentzMap 1 (X₀ z) + c) ∧
      IsLorentz31Isometry (fun x ↦ parabolicLorentzMap 1 x + c)) ∧
    (∃ (h : ℂ → ℂ) (M N M_τ : ℂ → ℝ) (X₀ X_τ : ℂ → Fin 4 → ℝ) (c : Fin 4 → ℝ),
      IsWeierstrassSecondKind Set.univ h M N ∧
      IsWeierstrassSecondKind Set.univ (ellipticH (Real.pi / 4) h) M_τ N ∧
      IsConformalSpacelikeOn minkowski31Sign Set.univ X₀ ∧
      IsMarginallyTrappedOn minkowski31Sign Set.univ X₀ ∧
      IsConformalSpacelikeOn minkowski31Sign Set.univ X_τ ∧
      IsMarginallyTrappedOn minkowski31Sign Set.univ X_τ ∧
      (∀ z ∈ (Set.univ : Set ℂ), X_τ z = ellipticLorentzMap (Real.pi / 4) (X₀ z) + c) ∧
      IsLorentz31Isometry (fun x ↦ ellipticLorentzMap (Real.pi / 4) x + c)) ∧
    (∃ (g : ℂ → ℂ) (P Q : ℂ → ℝ) (X₀ X_η : ℂ → Fin 4 → ℝ) (c : Fin 4 → ℝ),
      IsWeierstrassFirstKind Set.univ g P Q ∧
      IsWeierstrassFirstKind Set.univ (hyperbolicG 1 g) (hyperbolicP 1 P) (hyperbolicQ 1 Q) ∧
      IsConformalSpacelikeOn minkowski31Sign Set.univ X₀ ∧
      IsMarginallyTrappedOn minkowski31Sign Set.univ X₀ ∧
      IsConformalSpacelikeOn minkowski31Sign Set.univ X_η ∧
      IsMarginallyTrappedOn minkowski31Sign Set.univ X_η ∧
      (∀ z ∈ (Set.univ : Set ℂ), X_η z = hyperbolicLorentzMap 1 (X₀ z) + c) ∧
      IsLorentz31Isometry (fun x ↦ hyperbolicLorentzMap 1 x + c)) := by
  obtain ⟨hΩo, hΩs, -, ⟨g, P, Q, hw₁, -, hlam⟩, ⟨h, M, N, hw₂, -, -⟩⟩ :=
    integrableSystems_nonvacuity
  have hlam' : ∀ z ∈ (Set.univ : Set ℂ), 1 + I * (1 : ℝ) * g z ≠ 0 := fun z _ ↦ hlam z
  have hlam_ne : ∀ z ∈ (Set.univ : Set ℂ), g z ≠ -1 / (I * (1 : ℝ)) :=
    (hw₁.one_add_I_mul_ne_zero_iff 1).mp hlam'
  obtain ⟨Q₁, -, -, hw_p1, X₀₁, X₁, -, hconf₀₁, hmt₀₁, -, -, hconf₁, hmt₁, -, c₁, hc₁, hiso₁⟩ :=
    parabolic_deformation_geometry hΩo hΩs hw₁ 1 hlam'
  obtain ⟨Q₂, -, -, hw_p2, X₀₂, X₂, -, hconf₀₂, hmt₀₂, -, -, hconf₂, hmt₂, -, c₂, hc₂, hiso₂⟩ :=
    parabolic_deformation_geometry_of_ne hΩo hΩs hw₁ 1 hlam_ne
  obtain ⟨M_τ, -, -, hw_e, X₀e, X_e, -, hconf₀e, hmt₀e, -, -, hconfe, hmte, -, ce, hce, hisoe⟩ :=
    elliptic_deformation_geometry hΩo hΩs hw₂ (Real.pi / 4)
  obtain ⟨hw_h, X₀h, X_h, -, hconf₀h, hmt₀h, -, -, hconfh, hmth, -, ch, hch, hisoh⟩ :=
    hyperbolic_deformation_geometry hΩo hΩs hw₁ 1
  exact ⟨⟨g, P, Q, Q₁, X₀₁, X₁, c₁, hw₁, hw_p1, hconf₀₁, hmt₀₁, hconf₁, hmt₁, hc₁, hiso₁⟩,
    ⟨g, P, Q, Q₂, X₀₂, X₂, c₂, hw₁, hlam_ne, hw_p2, hconf₀₂, hmt₀₂, hconf₂, hmt₂, hc₂, hiso₂⟩,
    ⟨h, M, N, M_τ, X₀e, X_e, ce, hw₂, hw_e, hconf₀e, hmt₀e, hconfe, hmte, hce, hisoe⟩,
    ⟨g, P, Q, X₀h, X_h, ch, hw₁, hw_h, hconf₀h, hmt₀h, hconfh, hmth, hch, hisoh⟩⟩

end NonVacuity

end Papers.arxiv_2202_09800

