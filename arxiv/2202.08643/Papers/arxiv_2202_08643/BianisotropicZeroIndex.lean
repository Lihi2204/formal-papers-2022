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

public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Bi-Anisotropic Optical Dirac Equation and Free-Space Zero Index

Formalization of Section VIII.A (`General electromagnetic media`) of S. A. R. Horsley,
*Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`), under standard
Lean axioms.

## Main declarations

* `isHermitian_bianisotropicMatrix_iff`, `curl3DC_planar_dot`, `cross_eZ3_dot_cross_eZ3`,
  `opticalDirac_sixVector_inner`, `opticalDirac_directional_deriv`,
  `opticalDirac_zero_index_grad_eq_zero`, `bianisotropicZeroIndexCond_gyrotropy_reduction`,
  `gyrotropic_zero_index_iff_lam_eq`.
* `freeSpaceKzBianisotropy_mulVec`, `curl3DC_exp_kz_smul`, `freeSpaceMaxwell_kz_iff_opticalDirac`,
  `freeSpaceDispersion_iff_pm_sqrt`, `freeSpaceDispersion_gap_empty`,
  `freeSpaceDispersion_band_edge_iff`, `freeSpaceDispersion_band_edge_abs_iff`,
  `freeSpaceKz_zi1_eq`, `freeSpaceKz_zi2_eq`, `freeSpaceKz_ePlus3_zero_index_iff`,
  `freeSpaceKz_eMinus3_conj_zero_index_iff`, `freeSpaceKz_eMinus3_zero_index_iff`,
  `freeSpaceKz_ePlus3_conj_zero_index_iff`, `freeSpaceKz_neg_cauchyRiemann`,
  `freeSpaceKz_pos_reversal`, `freeSpaceKz_timeReversal_flip`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VIII.A (lines 923-1002): ,
, ,
, ,
, , ,
, and Figure 18(a).
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Electromagnetism Matrix
open scoped Matrix

/-! ### Bi-Anisotropic Optical Dirac Equation and Free-Space Zero Index -/

/-- Lossless condition (`eq:constitutive_relations`): the $6 \times 6$ block matrix
`bianisotropicMatrix ε μ ξ` is Hermitian if and only if $\varepsilon$ and $\mu$ are Hermitian. -/
theorem isHermitian_bianisotropicMatrix_iff (ε μ ξ : Mat3C) :
    (bianisotropicMatrix ε μ ξ).IsHermitian ↔ ε.IsHermitian ∧ μ.IsHermitian := by
  rw [bianisotropicMatrix_def, Matrix.IsHermitian]
  constructor
  · intro h
    constructor <;> ext i j
    · simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁] using
        congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j)
    · simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₂] using
        congr_fun (congr_fun h (Sum.inr i)) (Sum.inr j)
  · rintro ⟨hε, hμ⟩
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁] using
        congr_fun (congr_fun hε.eq i) j
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]
    · simpa [Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₂] using
        congr_fun (congr_fun hμ.eq i) j

private def proj2CLM : Vec3R →L[ℝ] Vec2R :=
  { toFun := fun y ↦ ![y 0, y 1]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp
    cont := continuous_pi fun i ↦ by fin_cases i <;> exact continuous_apply _ }

private lemma partialDerivC_planar_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : Vec2R → E) (x : Vec3R) (hG : DifferentiableAt ℝ G ![x 0, x 1]) :
    partialDerivC 0 (fun y : Vec3R ↦ G ![y 0, y 1]) x = coordDeriv 0 G ![x 0, x 1] ∧
      partialDerivC 1 (fun y : Vec3R ↦ G ![y 0, y 1]) x = coordDeriv 1 G ![x 0, x 1] ∧
      partialDerivC 2 (fun y : Vec3R ↦ G ![y 0, y 1]) x = 0 := by
  have hcomp : HasFDerivAt (fun y : Vec3R ↦ G (proj2CLM y))
      ((fderiv ℝ G (proj2CLM x)).comp proj2CLM.toContinuousLinearMap) x :=
    hG.hasFDerivAt.comp x proj2CLM.hasFDerivAt
  have hfun : (fun y : Vec3R ↦ G (proj2CLM y)) = fun y : Vec3R ↦ G ![y 0, y 1] := rfl
  have hp0 : proj2CLM (stdBasisR 0) = stdBasis 0 := by
    ext i; fin_cases i <;> simp [proj2CLM, stdBasisR_apply, stdBasis_apply]
  have hp1 : proj2CLM (stdBasisR 1) = stdBasis 1 := by
    ext i; fin_cases i <;> simp [proj2CLM, stdBasisR_apply, stdBasis_apply]
  have hp2 : proj2CLM (stdBasisR 2) = 0 := by
    ext i; fin_cases i <;> simp [proj2CLM, stdBasisR_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [partialDerivC_apply, ← hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change (fderiv ℝ G ![x 0, x 1]) (proj2CLM (stdBasisR 0)) = _
    rw [hp0, ← coordDeriv_apply]
  · rw [partialDerivC_apply, ← hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change (fderiv ℝ G ![x 0, x 1]) (proj2CLM (stdBasisR 1)) = _
    rw [hp1, ← coordDeriv_apply]
  · rw [partialDerivC_apply, ← hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    change (fderiv ℝ G ![x 0, x 1]) (proj2CLM (stdBasisR 2)) = _
    rw [hp2, map_zero]

/-- For an in-plane vector $v$ ($v_z = 0$) and a $z$-independent field $F(x, y)$, the dot product
$v \cdot (\nabla \times F)$ reduces to $v \cdot (\nabla F_z \times e_z)$. -/
theorem curl3DC_planar_dot {F : Vec2R → Vec3C} {x : Vec3R}
    (hF : DifferentiableAt ℝ F ![x 0, x 1]) {v : Vec3C} (hv : v 2 = 0) :
    v ⬝ᵥ curl3DC (fun y : Vec3R ↦ F ![y 0, y 1]) x =
      v ⬝ᵥ (![coordDeriv 0 (fun p ↦ F p 2) ![x 0, x 1],
        coordDeriv 1 (fun p ↦ F p 2) ![x 0, x 1], 0] ⨯₃ eZ3) := by
  have hF' := differentiableAt_pi.mp hF
  obtain ⟨_, _, h0z⟩ := partialDerivC_planar_comp (fun p ↦ F p 0) x (hF' 0)
  obtain ⟨_, _, h1z⟩ := partialDerivC_planar_comp (fun p ↦ F p 1) x (hF' 1)
  obtain ⟨h2x, h2y, _⟩ := partialDerivC_planar_comp (fun p ↦ F p 2) x (hF' 2)
  simp only [dotProduct, Fin.sum_univ_three, curl3DC_apply_zero, curl3DC_apply_one,
    curl3DC_apply_two, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, eZ3_zero, eZ3_one, eZ3_two, hv, h0z, h1z, h2x, h2y]
  ring

/-- Vector identity $(e \times e_z) \cdot (g \times e_z) = e \cdot g$ whenever $g_z = 0$. -/
theorem cross_eZ3_dot_cross_eZ3 (e g : Vec3C) (hg : g 2 = 0) :
    (e ⨯₃ eZ3) ⬝ᵥ (g ⨯₃ eZ3) = e ⬝ᵥ g := by
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, eZ3_zero,
    eZ3_one, eZ3_two, hg]
  ring

/-- Optical Dirac 6-vector inner product (`eq:optical_dirac` projected onto $(v_E, 0, v_H, 0)^T$):
isolates the out-of-plane field gradients $\nabla h_z \times e_z$ and $\nabla E_z \times e_z$. -/
theorem opticalDirac_sixVector_inner {E h : Vec2R → Vec3C} {x : Vec3R}
    (hE : DifferentiableAt ℝ E ![x 0, x 1]) (hh : DifferentiableAt ℝ h ![x 0, x 1])
    {k₀ : ℂ} {ε μ ξ : Mat3C}
    (hTop : Complex.I • curl3DC (fun y ↦ h ![y 0, y 1]) x =
      k₀ • (ε *ᵥ E ![x 0, x 1] + ξ *ᵥ h ![x 0, x 1]))
    (hBot : (-Complex.I) • curl3DC (fun y ↦ E ![y 0, y 1]) x =
      k₀ • (ξᴴ *ᵥ E ![x 0, x 1] + μ *ᵥ h ![x 0, x 1]))
    {vE vH : Vec3C} (hvE : vE 2 = 0) (hvH : vH 2 = 0) :
    Complex.I * (vE ⬝ᵥ (![coordDeriv 0 (fun p ↦ h p 2) ![x 0, x 1],
        coordDeriv 1 (fun p ↦ h p 2) ![x 0, x 1], 0] ⨯₃ eZ3) -
      vH ⬝ᵥ (![coordDeriv 0 (fun p ↦ E p 2) ![x 0, x 1],
        coordDeriv 1 (fun p ↦ E p 2) ![x 0, x 1], 0] ⨯₃ eZ3)) =
      k₀ * ((vE ᵥ* ε + vH ᵥ* ξᴴ) ⬝ᵥ E ![x 0, x 1] +
        (vH ᵥ* μ + vE ᵥ* ξ) ⬝ᵥ h ![x 0, x 1]) := by
  have hd1 := congr_arg (fun w : Vec3C ↦ vE ⬝ᵥ w) hTop
  have hd2 := congr_arg (fun w : Vec3C ↦ vH ⬝ᵥ w) hBot
  simp only [dotProduct_smul, smul_eq_mul, dotProduct_add, dotProduct_mulVec] at hd1 hd2
  rw [curl3DC_planar_dot hh hvE] at hd1
  rw [curl3DC_planar_dot hE hvH] at hd2
  calc Complex.I * (vE ⬝ᵥ (![coordDeriv 0 (fun p ↦ h p 2) ![x 0, x 1],
          coordDeriv 1 (fun p ↦ h p 2) ![x 0, x 1], 0] ⨯₃ eZ3) -
        vH ⬝ᵥ (![coordDeriv 0 (fun p ↦ E p 2) ![x 0, x 1],
          coordDeriv 1 (fun p ↦ E p 2) ![x 0, x 1], 0] ⨯₃ eZ3))
      = Complex.I * (vE ⬝ᵥ (![coordDeriv 0 (fun p ↦ h p 2) ![x 0, x 1],
          coordDeriv 1 (fun p ↦ h p 2) ![x 0, x 1], 0] ⨯₃ eZ3)) +
        (-Complex.I) * (vH ⬝ᵥ (![coordDeriv 0 (fun p ↦ E p 2) ![x 0, x 1],
          coordDeriv 1 (fun p ↦ E p 2) ![x 0, x 1], 0] ⨯₃ eZ3)) := by ring
    _ = k₀ * ((vE ᵥ* ε) ⬝ᵥ E ![x 0, x 1] + (vE ᵥ* ξ) ⬝ᵥ h ![x 0, x 1]) +
        k₀ * ((vH ᵥ* ξᴴ) ⬝ᵥ E ![x 0, x 1] + (vH ᵥ* μ) ⬝ᵥ h ![x 0, x 1]) := by rw [hd1, hd2]
    _ = k₀ * ((vE ᵥ* ε + vH ᵥ* ξᴴ) ⬝ᵥ E ![x 0, x 1] +
        (vH ᵥ* μ + vE ᵥ* ξ) ⬝ᵥ h ![x 0, x 1]) := by
        simp only [add_dotProduct]; ring

/-- Directional derivative identity (`eq:derivative_in_e_direction`, line 954): setting
$v_{E,H} = \alpha_{E,H} (e \times e_z)$ gives
$i e \cdot \nabla (\alpha_E h_z - \alpha_H E_z) = k_0 (e \times e_z) \cdot
[(\alpha_E \varepsilon + \alpha_H \xi^\dagger) E + (\alpha_H \mu + \alpha_E \xi) h]$. -/
theorem opticalDirac_directional_deriv {E h : Vec2R → Vec3C} {x : Vec3R}
    (hE : DifferentiableAt ℝ E ![x 0, x 1]) (hh : DifferentiableAt ℝ h ![x 0, x 1])
    {k₀ : ℂ} {ε μ ξ : Mat3C}
    (hTop : Complex.I • curl3DC (fun y ↦ h ![y 0, y 1]) x =
      k₀ • (ε *ᵥ E ![x 0, x 1] + ξ *ᵥ h ![x 0, x 1]))
    (hBot : (-Complex.I) • curl3DC (fun y ↦ E ![y 0, y 1]) x =
      k₀ • (ξᴴ *ᵥ E ![x 0, x 1] + μ *ᵥ h ![x 0, x 1]))
    (e : Vec3C) (αE αH : ℂ) :
    Complex.I * (e ⬝ᵥ ![coordDeriv 0 (fun p ↦ αE * h p 2 - αH * E p 2) ![x 0, x 1],
        coordDeriv 1 (fun p ↦ αE * h p 2 - αH * E p 2) ![x 0, x 1], 0]) =
      k₀ * (vecMul (e ⨯₃ eZ3) (αE • ε + αH • ξᴴ) ⬝ᵥ E ![x 0, x 1] +
        vecMul (e ⨯₃ eZ3) (αH • μ + αE • ξ) ⬝ᵥ h ![x 0, x 1]) := by
  have hvE : (αE • (e ⨯₃ eZ3)) 2 = 0 := by simp [cross_apply, eZ3_zero, eZ3_one]
  have hvH : (αH • (e ⨯₃ eZ3)) 2 = 0 := by simp [cross_apply, eZ3_zero, eZ3_one]
  have hsix := opticalDirac_sixVector_inner hE hh hTop hBot hvE hvH
  have hE2 := (differentiableAt_pi.mp hE) 2
  have hh2 := (differentiableAt_pi.mp hh) 2
  have hcd : ∀ i : Fin 2, coordDeriv i (fun p ↦ αE * h p 2 - αH * E p 2) ![x 0, x 1] =
      αE * coordDeriv i (fun p ↦ h p 2) ![x 0, x 1] -
        αH * coordDeriv i (fun p ↦ E p 2) ![x 0, x 1] := fun i ↦ by
    rw [coordDeriv_sub i (hh2.const_mul αE) (hE2.const_mul αH),
      coordDeriv_const_mul i αE hh2, coordDeriv_const_mul i αH hE2]
  have hLHS : e ⬝ᵥ ![coordDeriv 0 (fun p ↦ αE * h p 2 - αH * E p 2) ![x 0, x 1],
        coordDeriv 1 (fun p ↦ αE * h p 2 - αH * E p 2) ![x 0, x 1], 0] =
      (αE • (e ⨯₃ eZ3)) ⬝ᵥ (![coordDeriv 0 (fun p ↦ h p 2) ![x 0, x 1],
        coordDeriv 1 (fun p ↦ h p 2) ![x 0, x 1], 0] ⨯₃ eZ3) -
      (αH • (e ⨯₃ eZ3)) ⬝ᵥ (![coordDeriv 0 (fun p ↦ E p 2) ![x 0, x 1],
        coordDeriv 1 (fun p ↦ E p 2) ![x 0, x 1], 0] ⨯₃ eZ3) := by
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      cross_eZ3_dot_cross_eZ3 e _ rfl, cross_eZ3_dot_cross_eZ3 e _ rfl]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hcd 0, hcd 1]
    ring
  have hRHS1 : (αE • (e ⨯₃ eZ3)) ᵥ* ε + (αH • (e ⨯₃ eZ3)) ᵥ* ξᴴ =
      vecMul (e ⨯₃ eZ3) (αE • ε + αH • ξᴴ) := by
    ext j; simp [vecMul, dotProduct, Fin.sum_univ_three]; ring
  have hRHS2 : (αH • (e ⨯₃ eZ3)) ᵥ* μ + (αE • (e ⨯₃ eZ3)) ᵥ* ξ =
      vecMul (e ⨯₃ eZ3) (αH • μ + αE • ξ) := by
    ext j; simp [vecMul, dotProduct, Fin.sum_univ_three]; ring
  rw [hLHS, hsix, hRHS1, hRHS2]

/-- Under `bianisotropicZeroIndexCond e αE αH ε μ ξ`, the directional derivative
$e \cdot \nabla (\alpha_E h_z - \alpha_H E_z)$ vanishes (`eq:general_zero_index_condition`). -/
theorem opticalDirac_zero_index_grad_eq_zero {E h : Vec2R → Vec3C} {x : Vec3R}
    (hE : DifferentiableAt ℝ E ![x 0, x 1]) (hh : DifferentiableAt ℝ h ![x 0, x 1])
    {k₀ : ℂ} {ε μ ξ : Mat3C}
    (hTop : Complex.I • curl3DC (fun y ↦ h ![y 0, y 1]) x =
      k₀ • (ε *ᵥ E ![x 0, x 1] + ξ *ᵥ h ![x 0, x 1]))
    (hBot : (-Complex.I) • curl3DC (fun y ↦ E ![y 0, y 1]) x =
      k₀ • (ξᴴ *ᵥ E ![x 0, x 1] + μ *ᵥ h ![x 0, x 1]))
    {e : Vec3C} {αE αH : ℂ} (hzi : bianisotropicZeroIndexCond e αE αH ε μ ξ) :
    e ⬝ᵥ ![coordDeriv 0 (fun p ↦ αE * h p 2 - αH * E p 2) ![x 0, x 1],
      coordDeriv 1 (fun p ↦ αE * h p 2 - αH * E p 2) ![x 0, x 1], 0] = 0 := by
  have hdir := opticalDirac_directional_deriv hE hh hTop hBot e αE αH
  obtain ⟨hc1, hc2⟩ := (bianisotropicZeroIndexCond_iff).mp hzi
  rw [hc1, hc2, zero_dotProduct, zero_dotProduct, add_zero, mul_zero] at hdir
  exact (mul_eq_zero.mp hdir).resolve_left Complex.I_ne_zero

/-- Specialization of `bianisotropicZeroIndexCond` to $\alpha_H = 0, \xi = 0$ (line 961):
recovers the gyrotropic condition $(e \times e_z) \cdot \varepsilon = 0$ when $\alpha_E \neq 0$. -/
theorem bianisotropicZeroIndexCond_gyrotropy_reduction (e : Vec3C) {αE : ℂ} (hαE : αE ≠ 0)
    (ε μ : Mat3C) :
    bianisotropicZeroIndexCond e αE 0 ε μ 0 ↔ vecMul (e ⨯₃ eZ3) ε = 0 := by
  rw [bianisotropicZeroIndexCond_iff]
  simp only [zero_smul, smul_zero, add_zero, Matrix.conjTranspose_zero, Matrix.vecMul_zero,
    and_true]
  have hvec : vecMul (e ⨯₃ eZ3) (αE • ε) = αE • vecMul (e ⨯₃ eZ3) ε := by
    ext j; simp [vecMul, dotProduct, Fin.sum_univ_three]; ring
  rw [hvec, smul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hαE, fun h ↦ Or.inr h⟩

/-- For gyrotropic permittivity $\varepsilon = \begin{pmatrix} \lambda & -i\alpha & 0 \\
i\alpha & \lambda & 0 \\ 0 & 0 & \varepsilon_{zz} \end{pmatrix}$, the reduced zero-index
condition holds along $e_+$ iff $\lambda = \alpha$ and along $e_-$ iff $\lambda = -\alpha$. -/
theorem gyrotropic_zero_index_iff_lam_eq (lam α εzz : ℂ) (μ : Mat3C) :
    let ε : Mat3C := Matrix.of
      ![![lam, -Complex.I * α, 0], ![Complex.I * α, lam, 0], ![0, 0, εzz]]
    (bianisotropicZeroIndexCond ePlus3 1 0 ε μ 0 ↔ lam = α) ∧
      (bianisotropicZeroIndexCond eMinus3 1 0 ε μ 0 ↔ lam = -α) := by
  dsimp only
  have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  rw [bianisotropicZeroIndexCond_gyrotropy_reduction _ one_ne_zero,
    bianisotropicZeroIndexCond_gyrotropy_reduction _ one_ne_zero]
  constructor <;> constructor
  · intro h
    have h0 := congr_fun h 0
    simp only [vecMul, dotProduct, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two,
      ePlus3_zero, ePlus3_one, ePlus3_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Pi.zero_apply] at h0
    have hmul : (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (lam - α) = 0 := by
      linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero Complex.I_ne_zero hrt2))
  · rintro rfl
    ext j; fin_cases j
    · simp [vecMul, dotProduct, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two,
        ePlus3_zero, ePlus3_one, ePlus3_two]; ring
    · simp [vecMul, dotProduct, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two,
        ePlus3_zero, ePlus3_one, ePlus3_two]; ring_nf; rw [Complex.I_sq]; ring
    · simp [vecMul, dotProduct, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two,
        ePlus3_zero, ePlus3_one, ePlus3_two]
  · intro h
    have h0 := congr_fun h 0
    simp only [vecMul, dotProduct, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two,
      eMinus3_zero, eMinus3_one, eMinus3_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Pi.zero_apply] at h0
    have hmul : (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (lam + α) = 0 := by
      linear_combination h0
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hrt2))
  · rintro rfl
    ext j; fin_cases j
    · simp [vecMul, dotProduct, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two,
        eMinus3_zero, eMinus3_one, eMinus3_two]; ring
    · simp [vecMul, dotProduct, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two,
        eMinus3_zero, eMinus3_one, eMinus3_two]; ring_nf; rw [Complex.I_sq]; ring
    · simp [vecMul, dotProduct, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two,
        eMinus3_zero, eMinus3_one, eMinus3_two]

/-- Action of `freeSpaceKzBianisotropy kz k₀` as $(k_z / k_0) (e_z \times v)$. -/
theorem freeSpaceKzBianisotropy_mulVec (kz k₀ : ℝ) (v : Vec3C) :
    freeSpaceKzBianisotropy kz k₀ *ᵥ v = ((kz / k₀ : ℝ) : ℂ) • (eZ3 ⨯₃ v) := by
  ext i; fin_cases i <;>
    simp [freeSpaceKzBianisotropy_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply,
      eZ3_zero, eZ3_one, eZ3_two]

/-- Curl of an out-of-plane propagating field $e^{i k_z z} F(x, y)$:
$\nabla \times (e^{i k_z z} F) = e^{i k_z z} (\nabla_\parallel \times F + i k_z e_z \times F)$. -/
theorem curl3DC_exp_kz_smul (kz : ℝ) {F : Vec2R → Vec3C} {x : Vec3R}
    (hF : DifferentiableAt ℝ F ![x 0, x 1]) :
    curl3DC (fun y : Vec3R ↦ Complex.exp (Complex.I * (kz : ℂ) * (y 2 : ℂ)) • F ![y 0, y 1]) x =
      Complex.exp (Complex.I * (kz : ℂ) * (x 2 : ℂ)) •
        (curl3DC (fun y : Vec3R ↦ F ![y 0, y 1]) x +
          (Complex.I * (kz : ℂ)) • (eZ3 ⨯₃ F ![x 0, x 1])) := by
  have hphase : (fun y : Vec3R ↦ Complex.exp (Complex.I * (kz : ℂ) * (y 2 : ℂ))) =
      planeWavePhase kz ![0, 0, 1] := by
    ext y; simp [planeWavePhase_apply, dotProduct, Fin.sum_univ_three]
  have hF3 : DifferentiableAt ℝ (fun y : Vec3R ↦ F ![y 0, y 1]) x := by
    change DifferentiableAt ℝ (fun y : Vec3R ↦ F (proj2CLM y)) x
    exact hF.comp x proj2CLM.differentiableAt
  have hcurl := curl3DC_smul_field (hphase ▸ differentiableAt_planeWavePhase kz ![0, 0, 1] x) hF3
  have hgrad := grad3DC_planeWavePhase kz ![0, 0, 1] x
  have hez : realToComplexVec ![0, 0, 1] = eZ3 := by
    ext i; fin_cases i <;> simp [realToComplexVec_apply]
  rw [← hphase] at hgrad
  rw [hgrad, hez] at hcurl
  have hcross : crossProduct ((Complex.I * (kz : ℂ) *
      Complex.exp (Complex.I * (kz : ℂ) * (x 2 : ℂ))) • eZ3) (F ![x 0, x 1]) =
      Complex.exp (Complex.I * (kz : ℂ) * (x 2 : ℂ)) •
        ((Complex.I * (kz : ℂ)) • (eZ3 ⨯₃ F ![x 0, x 1])) := by
    ext i; fin_cases i <;> simp [cross_apply, eZ3_zero, eZ3_one, eZ3_two] <;> ring
  change curl3DC (fun y : Vec3R ↦ Complex.exp (Complex.I * (kz : ℂ) * (y 2 : ℂ)) •
      F ![y 0, y 1]) x =
    crossProduct ((Complex.I * (kz : ℂ) *
        Complex.exp (Complex.I * (kz : ℂ) * (x 2 : ℂ))) • eZ3) (F ![x 0, x 1]) +
      Complex.exp (Complex.I * (kz : ℂ) * (x 2 : ℂ)) •
        curl3DC (fun y : Vec3R ↦ F ![y 0, y 1]) x at hcurl
  rw [hcurl, hcross, ← smul_add, add_comm]

/-- Equivalence between free-space 3D time-harmonic Maxwell equations for $e^{i k_z z} (E, h)$
and the 2D optical Dirac system with $\varepsilon = \mu = I_3$ and $\xi = (k_z/k_0) e_z \times$
(`lines 975-980`). -/
theorem freeSpaceMaxwell_kz_iff_opticalDirac (kz : ℝ) {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    {E h : Vec2R → Vec3C} {x : Vec3R}
    (hE : DifferentiableAt ℝ E ![x 0, x 1]) (hh : DifferentiableAt ℝ h ![x 0, x 1]) :
    let Ez : Vec3R → Vec3C := fun y ↦ Complex.exp (Complex.I * (kz : ℂ) * (y 2 : ℂ)) • E ![y 0, y 1]
    let hz : Vec3R → Vec3C := fun y ↦ Complex.exp (Complex.I * (kz : ℂ) * (y 2 : ℂ)) • h ![y 0, y 1]
    (curl3DC Ez x = (Complex.I * (k₀ : ℂ)) • hz x ∧
        curl3DC hz x = (-Complex.I * (k₀ : ℂ)) • Ez x) ↔
      (Complex.I • curl3DC (fun y ↦ h ![y 0, y 1]) x =
          (k₀ : ℂ) • (1 *ᵥ E ![x 0, x 1] + freeSpaceKzBianisotropy kz k₀ *ᵥ h ![x 0, x 1]) ∧
        (-Complex.I) • curl3DC (fun y ↦ E ![y 0, y 1]) x =
          (k₀ : ℂ) • ((freeSpaceKzBianisotropy kz k₀)ᴴ *ᵥ E ![x 0, x 1] +
            1 *ᵥ h ![x 0, x 1])) := by
  dsimp only
  have hexp_ne : Complex.exp (Complex.I * (kz : ℂ) * (x 2 : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hk₀C : (k₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₀
  have hxiH : (freeSpaceKzBianisotropy kz k₀)ᴴ *ᵥ E ![x 0, x 1] =
      -((kz / k₀ : ℝ) : ℂ) • (eZ3 ⨯₃ E ![x 0, x 1]) := by
    ext i; fin_cases i <;>
      simp [freeSpaceKzBianisotropy_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross_apply,
        eZ3_zero, eZ3_one, eZ3_two, Matrix.conjTranspose_apply]
  rw [curl3DC_exp_kz_smul kz hE, curl3DC_exp_kz_smul kz hh, freeSpaceKzBianisotropy_mulVec, hxiH,
    Matrix.one_mulVec, Matrix.one_mulVec]
  have h1 : Complex.exp (Complex.I * (kz : ℂ) * (x 2 : ℂ)) •
        (curl3DC (fun y ↦ E ![y 0, y 1]) x + (Complex.I * (kz : ℂ)) • (eZ3 ⨯₃ E ![x 0, x 1])) =
      (Complex.I * (k₀ : ℂ)) •
        (Complex.exp (Complex.I * (kz : ℂ) * (x 2 : ℂ)) • h ![x 0, x 1]) ↔
      (-Complex.I) • curl3DC (fun y ↦ E ![y 0, y 1]) x =
        (k₀ : ℂ) • (-((kz / k₀ : ℝ) : ℂ) • (eZ3 ⨯₃ E ![x 0, x 1]) + h ![x 0, x 1]) := by
    rw [smul_comm (Complex.I * (k₀ : ℂ)) _ (h ![x 0, x 1]), smul_right_inj hexp_ne]
    simp only [funext_iff, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.ofReal_div]
    refine forall_congr' fun i ↦ ?_
    constructor <;> intro hi
    · have hi' := congr_arg (-Complex.I * ·) hi
      calc (-Complex.I) * curl3DC (fun y ↦ E ![y 0, y 1]) x i
          = (-Complex.I) * (Complex.I * (k₀ : ℂ) * h ![x 0, x 1] i) -
              (-Complex.I) * ((Complex.I * (kz : ℂ)) * (eZ3 ⨯₃ E ![x 0, x 1]) i) := by
            linear_combination hi'
        _ = (k₀ : ℂ) * (-((kz : ℂ) / (k₀ : ℂ)) * (eZ3 ⨯₃ E ![x 0, x 1]) i +
              h ![x 0, x 1] i) := by
            field_simp [hk₀C]; ring_nf; rw [Complex.I_sq]; ring
    · calc curl3DC (fun y ↦ E ![y 0, y 1]) x i + (Complex.I * (kz : ℂ)) * (eZ3 ⨯₃ E ![x 0, x 1]) i
          = Complex.I * ((-Complex.I) * curl3DC (fun y ↦ E ![y 0, y 1]) x i) +
              (Complex.I * (kz : ℂ)) * (eZ3 ⨯₃ E ![x 0, x 1]) i := by
            ring_nf; rw [Complex.I_sq]; ring
        _ = Complex.I * ((k₀ : ℂ) * (-((kz : ℂ) / (k₀ : ℂ)) * (eZ3 ⨯₃ E ![x 0, x 1]) i +
              h ![x 0, x 1] i)) + (Complex.I * (kz : ℂ)) * (eZ3 ⨯₃ E ![x 0, x 1]) i := by rw [hi]
        _ = Complex.I * (k₀ : ℂ) * h ![x 0, x 1] i := by field_simp [hk₀C]; ring
  have h2 : Complex.exp (Complex.I * (kz : ℂ) * (x 2 : ℂ)) •
        (curl3DC (fun y ↦ h ![y 0, y 1]) x + (Complex.I * (kz : ℂ)) • (eZ3 ⨯₃ h ![x 0, x 1])) =
      (-Complex.I * (k₀ : ℂ)) •
        (Complex.exp (Complex.I * (kz : ℂ) * (x 2 : ℂ)) • E ![x 0, x 1]) ↔
      Complex.I • curl3DC (fun y ↦ h ![y 0, y 1]) x =
        (k₀ : ℂ) • (E ![x 0, x 1] + ((kz / k₀ : ℝ) : ℂ) • (eZ3 ⨯₃ h ![x 0, x 1])) := by
    rw [smul_comm (-Complex.I * (k₀ : ℂ)) _ (E ![x 0, x 1]), smul_right_inj hexp_ne]
    simp only [funext_iff, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.ofReal_div]
    refine forall_congr' fun i ↦ ?_
    constructor <;> intro hi
    · have hi' := congr_arg (Complex.I * ·) hi
      calc Complex.I * curl3DC (fun y ↦ h ![y 0, y 1]) x i
          = Complex.I * (-Complex.I * (k₀ : ℂ) * E ![x 0, x 1] i) -
              Complex.I * ((Complex.I * (kz : ℂ)) * (eZ3 ⨯₃ h ![x 0, x 1]) i) := by
            linear_combination hi'
        _ = (k₀ : ℂ) * (E ![x 0, x 1] i + (kz : ℂ) / (k₀ : ℂ) * (eZ3 ⨯₃ h ![x 0, x 1]) i) := by
            field_simp [hk₀C]; ring_nf; rw [Complex.I_sq]; ring
    · calc curl3DC (fun y ↦ h ![y 0, y 1]) x i + (Complex.I * (kz : ℂ)) * (eZ3 ⨯₃ h ![x 0, x 1]) i
          = (-Complex.I) * (Complex.I * curl3DC (fun y ↦ h ![y 0, y 1]) x i) +
              (Complex.I * (kz : ℂ)) * (eZ3 ⨯₃ h ![x 0, x 1]) i := by
            ring_nf; rw [Complex.I_sq]; ring
        _ = (-Complex.I) * ((k₀ : ℂ) * (E ![x 0, x 1] i +
              (kz : ℂ) / (k₀ : ℂ) * (eZ3 ⨯₃ h ![x 0, x 1]) i)) +
              (Complex.I * (kz : ℂ)) * (eZ3 ⨯₃ h ![x 0, x 1]) i := by rw [hi]
        _ = (-Complex.I * (k₀ : ℂ)) * E ![x 0, x 1] i := by field_simp [hk₀C]; ring
  rw [h1, h2, and_comm]

/-- Matrix equivalence `eq:zi1` (line 990) for free-space $\varepsilon = \mu = I_3$ and
$\xi = \mathrm{freeSpaceKzBianisotropy}\;k_z\;k_0$. -/
theorem freeSpaceKz_zi1_eq (e : Vec3C) (αE αH : ℂ) (kz k₀ : ℝ) :
    vecMul (e ⨯₃ eZ3) (αE • (1 : Mat3C) + αH • (freeSpaceKzBianisotropy kz k₀)ᴴ) =
      vecMul ![e 1, -e 0, 0] (Matrix.of
        ![![αE, αH * ((kz / k₀ : ℝ) : ℂ), 0],
          ![-αH * ((kz / k₀ : ℝ) : ℂ), αE, 0],
          ![0, 0, αE]]) := by
  ext j; fin_cases j <;>
    simp [vecMul, dotProduct, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two,
      freeSpaceKzBianisotropy_def, Matrix.conjTranspose_apply]

/-- Matrix equivalence `eq:zi2` (line 994) for free-space $\varepsilon = \mu = I_3$ and
$\xi = \mathrm{freeSpaceKzBianisotropy}\;k_z\;k_0$. -/
theorem freeSpaceKz_zi2_eq (e : Vec3C) (αE αH : ℂ) (kz k₀ : ℝ) :
    vecMul (e ⨯₃ eZ3) (αH • (1 : Mat3C) + αE • freeSpaceKzBianisotropy kz k₀) =
      vecMul ![e 1, -e 0, 0] (Matrix.of
        ![![αH, -αE * ((kz / k₀ : ℝ) : ℂ), 0],
          ![αE * ((kz / k₀ : ℝ) : ℂ), αH, 0],
          ![0, 0, αH]]) := by
  ext j; fin_cases j <;>
    simp [vecMul, dotProduct, Fin.sum_univ_three, cross_apply, eZ3_zero, eZ3_one, eZ3_two,
      freeSpaceKzBianisotropy_def]

private lemma freeSpaceKz_cond_linear_iff (kz k₀ : ℝ) (hk₀ : k₀ ≠ 0) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (e : Vec3C) (αH : ℂ)
    (hcol0 : vecMul (e ⨯₃ eZ3) ((1 : ℂ) • (1 : Mat3C) + αH • (freeSpaceKzBianisotropy kz k₀)ᴴ) 0 =
      (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (1 + (s : ℂ) * ((kz / k₀ : ℝ) : ℂ)) ∨
      vecMul (e ⨯₃ eZ3) ((1 : ℂ) • (1 : Mat3C) + αH • (freeSpaceKzBianisotropy kz k₀)ᴴ) 0 =
      (-Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (1 + (s : ℂ) * ((kz / k₀ : ℝ) : ℂ)))
    (hvanish : s * (kz / k₀) = -1 →
      bianisotropicZeroIndexCond e 1 αH 1 1 (freeSpaceKzBianisotropy kz k₀)) :
    bianisotropicZeroIndexCond e 1 αH 1 1 (freeSpaceKzBianisotropy kz k₀) ↔ kz = -s * k₀ := by
  have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  constructor
  · intro hcond
    have h0 := congr_fun ((bianisotropicZeroIndexCond_iff).mp hcond).1 0
    simp only [Pi.zero_apply] at h0
    have hzero : 1 + (s : ℂ) * ((kz / k₀ : ℝ) : ℂ) = 0 := by
      rcases hcol0 with hc | hc <;> rw [hc, mul_eq_zero] at h0
      · exact h0.resolve_left (mul_ne_zero Complex.I_ne_zero hrt2)
      · exact h0.resolve_left (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hrt2)
    have hR : 1 + s * (kz / k₀) = 0 :=
      Complex.ofReal_injective (by simpa [Complex.ofReal_add, Complex.ofReal_mul] using hzero)
    rcases hs with rfl | rfl
    · have hkdiv : kz / k₀ = -1 := by linarith
      rw [div_eq_iff hk₀] at hkdiv; linarith
    · have hkdiv : kz / k₀ = 1 := by linarith
      rw [div_eq_iff hk₀] at hkdiv; linarith
  · intro hkz
    apply hvanish
    rw [hkz]
    rcases hs with rfl | rfl <;> field_simp [hk₀]

/-- Effective free-space zero-index condition (`eq:effective-zero-index`): for $k_0 \neq 0$,
`bianisotropicZeroIndexCond ePlus3 1 Complex.I 1 1 (freeSpaceKzBianisotropy kz k₀) ↔ kz = -k₀`. -/
theorem freeSpaceKz_ePlus3_zero_index_iff (kz : ℝ) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) :
    bianisotropicZeroIndexCond ePlus3 1 Complex.I 1 1 (freeSpaceKzBianisotropy kz k₀) ↔
      kz = -k₀ := by
  simpa using freeSpaceKz_cond_linear_iff kz k₀ hk₀ 1 (Or.inl rfl) ePlus3 Complex.I
    (Or.inl (by
      rw [freeSpaceKz_zi1_eq]
      simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one]; ring))
    (fun hdiv ↦ by
      rw [bianisotropicZeroIndexCond_iff, freeSpaceKz_zi1_eq, freeSpaceKz_zi2_eq]
      have hC : ((kz / k₀ : ℝ) : ℂ) = -1 := by exact_mod_cast (by linarith : kz / k₀ = -1)
      constructor <;> ext j <;> fin_cases j
      · simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, hC]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, hC]
        ring_nf; rw [Complex.I_sq]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, hC]
      · simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, hC]
        ring_nf; rw [Complex.I_sq]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, hC]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, hC])

/-- Opposite polarization $(h + i E)$ at $k_z = -k_0$ corresponds to $e_-$:
`bianisotropicZeroIndexCond eMinus3 1 (-Complex.I) 1 1 (freeSpaceKzBianisotropy kz k₀) ↔
kz = -k₀`. -/
theorem freeSpaceKz_eMinus3_conj_zero_index_iff (kz : ℝ) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) :
    bianisotropicZeroIndexCond eMinus3 1 (-Complex.I) 1 1 (freeSpaceKzBianisotropy kz k₀) ↔
      kz = -k₀ := by
  simpa using freeSpaceKz_cond_linear_iff kz k₀ hk₀ 1 (Or.inl rfl) eMinus3 (-Complex.I)
    (Or.inr (by
      rw [freeSpaceKz_zi1_eq]
      simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one]; ring))
    (fun hdiv ↦ by
      rw [bianisotropicZeroIndexCond_iff, freeSpaceKz_zi1_eq, freeSpaceKz_zi2_eq]
      have hC : ((kz / k₀ : ℝ) : ℂ) = -1 := by exact_mod_cast (by linarith : kz / k₀ = -1)
      constructor <;> ext j <;> fin_cases j
      · simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, hC]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, hC]
        ring_nf; rw [Complex.I_sq]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, hC]
      · simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, hC]
        ring_nf; rw [Complex.I_sq]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, hC]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, hC])

/-- Sense-of-rotation reversal (`line 1000`): for $k_z = +k_0$, the $(h - i E)$ polarization
obeys the zero-index condition along $e_-$. -/
theorem freeSpaceKz_eMinus3_zero_index_iff (kz : ℝ) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) :
    bianisotropicZeroIndexCond eMinus3 1 Complex.I 1 1 (freeSpaceKzBianisotropy kz k₀) ↔
      kz = k₀ := by
  simpa using freeSpaceKz_cond_linear_iff kz k₀ hk₀ (-1) (Or.inr rfl) eMinus3 Complex.I
    (Or.inr (by
      rw [freeSpaceKz_zi1_eq]
      simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one]; ring))
    (fun hdiv ↦ by
      rw [bianisotropicZeroIndexCond_iff, freeSpaceKz_zi1_eq, freeSpaceKz_zi2_eq]
      have hC : ((kz / k₀ : ℝ) : ℂ) = 1 := by exact_mod_cast (by linarith : kz / k₀ = 1)
      constructor <;> ext j <;> fin_cases j
      · simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, hC]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, hC]
        ring_nf; rw [Complex.I_sq]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, hC]
      · simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, hC]
        ring_nf; rw [Complex.I_sq]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, hC]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, hC])

/-- Sense-of-rotation reversal (`line 1000`): for $k_z = +k_0$, the $(h + i E)$ polarization
obeys the zero-index condition along $e_+$. -/
theorem freeSpaceKz_ePlus3_conj_zero_index_iff (kz : ℝ) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) :
    bianisotropicZeroIndexCond ePlus3 1 (-Complex.I) 1 1 (freeSpaceKzBianisotropy kz k₀) ↔
      kz = k₀ := by
  simpa using freeSpaceKz_cond_linear_iff kz k₀ hk₀ (-1) (Or.inr rfl) ePlus3 (-Complex.I)
    (Or.inl (by
      rw [freeSpaceKz_zi1_eq]
      simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one]; ring))
    (fun hdiv ↦ by
      rw [bianisotropicZeroIndexCond_iff, freeSpaceKz_zi1_eq, freeSpaceKz_zi2_eq]
      have hC : ((kz / k₀ : ℝ) : ℂ) = 1 := by exact_mod_cast (by linarith : kz / k₀ = 1)
      constructor <;> ext j <;> fin_cases j
      · simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, hC]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, hC]
        ring_nf; rw [Complex.I_sq]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, hC]
      · simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, hC]
        ring_nf; rw [Complex.I_sq]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, hC]; ring
      · simp [vecMul, dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, hC])

private lemma ePlus3_dot_grad_eq_zero_iff (f : Vec2R → ℂ) (x : Vec2R) :
    ePlus3 ⬝ᵥ ![coordDeriv 0 f x, coordDeriv 1 f x, 0] = 0 ↔ wirtingerDbar f x = 0 := by
  have hdot : ePlus3 ⬝ᵥ ![coordDeriv 0 f x, coordDeriv 1 f x, 0] =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * wirtingerDbar f x := by
    simp [dotProduct, Fin.sum_univ_three, ePlus3_zero, ePlus3_one, ePlus3_two, wirtingerDbar_apply]
    ring
  have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  rw [hdot, mul_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left hrt2, fun h0 ↦ Or.inr h0⟩

private lemma eMinus3_dot_grad_eq_zero_iff (f : Vec2R → ℂ) (x : Vec2R) :
    eMinus3 ⬝ᵥ ![coordDeriv 0 f x, coordDeriv 1 f x, 0] = 0 ↔ wirtingerDz f x = 0 := by
  have hdot : eMinus3 ⬝ᵥ ![coordDeriv 0 f x, coordDeriv 1 f x, 0] =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * wirtingerDz f x := by
    simp [dotProduct, Fin.sum_univ_three, eMinus3_zero, eMinus3_one, eMinus3_two, wirtingerDz_apply]
    ring
  have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  rw [hdot, mul_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left hrt2, fun h0 ↦ Or.inr h0⟩

/-- Free-space Cauchy-Riemann reduction at $k_z = -k_0$ (`eq:effective-zero-index`, line 1000):
$h_z - i E_z$ satisfies `wirtingerDbar = 0` ($\partial_x + i \partial_y = 0$), while $h_z + i E_z$
satisfies `wirtingerDz = 0` ($\partial_x - i \partial_y = 0$). -/
theorem freeSpaceKz_neg_cauchyRiemann {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {E h : Vec2R → Vec3C} {x : Vec3R}
    (hE : DifferentiableAt ℝ E ![x 0, x 1]) (hh : DifferentiableAt ℝ h ![x 0, x 1])
    (hMax1 : curl3DC (fun y ↦ Complex.exp (Complex.I * (-k₀ : ℂ) * (y 2 : ℂ)) • E ![y 0, y 1]) x =
      (Complex.I * (k₀ : ℂ)) •
        (Complex.exp (Complex.I * (-k₀ : ℂ) * (x 2 : ℂ)) • h ![x 0, x 1]))
    (hMax2 : curl3DC (fun y ↦ Complex.exp (Complex.I * (-k₀ : ℂ) * (y 2 : ℂ)) • h ![y 0, y 1]) x =
      (-Complex.I * (k₀ : ℂ)) •
        (Complex.exp (Complex.I * (-k₀ : ℂ) * (x 2 : ℂ)) • E ![x 0, x 1])) :
    wirtingerDbar (fun p ↦ h p 2 - Complex.I * E p 2) ![x 0, x 1] = 0 ∧
      wirtingerDz (fun p ↦ h p 2 + Complex.I * E p 2) ![x 0, x 1] = 0 := by
  have hMax1' : curl3DC (fun y ↦ Complex.exp (Complex.I * ((-k₀ : ℝ) : ℂ) * (y 2 : ℂ)) •
      E ![y 0, y 1]) x = (Complex.I * (k₀ : ℂ)) •
        (Complex.exp (Complex.I * ((-k₀ : ℝ) : ℂ) * (x 2 : ℂ)) • h ![x 0, x 1]) := by
    simpa [Complex.ofReal_neg] using hMax1
  have hMax2' : curl3DC (fun y ↦ Complex.exp (Complex.I * ((-k₀ : ℝ) : ℂ) * (y 2 : ℂ)) •
      h ![y 0, y 1]) x = (-Complex.I * (k₀ : ℂ)) •
        (Complex.exp (Complex.I * ((-k₀ : ℝ) : ℂ) * (x 2 : ℂ)) • E ![x 0, x 1]) := by
    simpa [Complex.ofReal_neg] using hMax2
  obtain ⟨hTop, hBot⟩ := (freeSpaceMaxwell_kz_iff_opticalDirac (-k₀) hk₀ hE hh).mp ⟨hMax1', hMax2'⟩
  have hzi1 := (freeSpaceKz_ePlus3_zero_index_iff (-k₀) hk₀).mpr rfl
  have hzi2 := (freeSpaceKz_eMinus3_conj_zero_index_iff (-k₀) hk₀).mpr rfl
  have hg1 := opticalDirac_zero_index_grad_eq_zero hE hh hTop hBot hzi1
  have hg2 := opticalDirac_zero_index_grad_eq_zero hE hh hTop hBot hzi2
  simp only [one_mul] at hg1 hg2
  have hg2' : eMinus3 ⬝ᵥ ![coordDeriv 0 (fun p ↦ h p 2 + Complex.I * E p 2) ![x 0, x 1],
      coordDeriv 1 (fun p ↦ h p 2 + Complex.I * E p 2) ![x 0, x 1], 0] = 0 := by
    simpa [sub_neg_eq_add] using hg2
  exact ⟨(ePlus3_dot_grad_eq_zero_iff _ _).mp hg1, (eMinus3_dot_grad_eq_zero_iff _ _).mp hg2'⟩

/-- Free-space Cauchy-Riemann sense reversal at $k_z = +k_0$ (`line 1000`):
$h_z - i E_z$ satisfies `wirtingerDz = 0` and $h_z + i E_z$ satisfies `wirtingerDbar = 0`. -/
theorem freeSpaceKz_pos_reversal {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {E h : Vec2R → Vec3C} {x : Vec3R}
    (hE : DifferentiableAt ℝ E ![x 0, x 1]) (hh : DifferentiableAt ℝ h ![x 0, x 1])
    (hMax1 : curl3DC (fun y ↦ Complex.exp (Complex.I * (k₀ : ℂ) * (y 2 : ℂ)) • E ![y 0, y 1]) x =
      (Complex.I * (k₀ : ℂ)) •
        (Complex.exp (Complex.I * (k₀ : ℂ) * (x 2 : ℂ)) • h ![x 0, x 1]))
    (hMax2 : curl3DC (fun y ↦ Complex.exp (Complex.I * (k₀ : ℂ) * (y 2 : ℂ)) • h ![y 0, y 1]) x =
      (-Complex.I * (k₀ : ℂ)) •
        (Complex.exp (Complex.I * (k₀ : ℂ) * (x 2 : ℂ)) • E ![x 0, x 1])) :
    wirtingerDz (fun p ↦ h p 2 - Complex.I * E p 2) ![x 0, x 1] = 0 ∧
      wirtingerDbar (fun p ↦ h p 2 + Complex.I * E p 2) ![x 0, x 1] = 0 := by
  obtain ⟨hTop, hBot⟩ := (freeSpaceMaxwell_kz_iff_opticalDirac k₀ hk₀ hE hh).mp ⟨hMax1, hMax2⟩
  have hzi1 := (freeSpaceKz_eMinus3_zero_index_iff k₀ hk₀).mpr rfl
  have hzi2 := (freeSpaceKz_ePlus3_conj_zero_index_iff k₀ hk₀).mpr rfl
  have hg1 := opticalDirac_zero_index_grad_eq_zero hE hh hTop hBot hzi1
  have hg2 := opticalDirac_zero_index_grad_eq_zero hE hh hTop hBot hzi2
  simp only [one_mul] at hg1 hg2
  have hg2' : ePlus3 ⬝ᵥ ![coordDeriv 0 (fun p ↦ h p 2 + Complex.I * E p 2) ![x 0, x 1],
      coordDeriv 1 (fun p ↦ h p 2 + Complex.I * E p 2) ![x 0, x 1], 0] = 0 := by
    simpa [sub_neg_eq_add] using hg2
  exact ⟨(eMinus3_dot_grad_eq_zero_iff _ _).mp hg1, (ePlus3_dot_grad_eq_zero_iff _ _).mp hg2'⟩

/-- Free-space out-of-plane dispersion relation (`eq:free-space-dispersion`, line 971):
$k_x^2 + k_y^2 + k_z^2 = k_0^2$ if and only if
$k_0 = \pm \sqrt{k_x^2 + k_y^2 + k_z^2}$. -/
theorem freeSpaceDispersion_iff_pm_sqrt (kx ky kz k₀ : ℝ) :
    kx ^ 2 + ky ^ 2 + kz ^ 2 = k₀ ^ 2 ↔
      k₀ = Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2) ∨
        k₀ = -Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2) := by
  have hnn : 0 ≤ kx ^ 2 + ky ^ 2 + kz ^ 2 := by positivity
  constructor
  · intro h
    have hsq : k₀ ^ 2 = (Real.sqrt (kx ^ 2 + ky ^ 2 + kz ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hnn, h]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · rintro (rfl | rfl)
    · exact (Real.sq_sqrt hnn).symm
    · rw [neg_sq, Real.sq_sqrt hnn]

/-- Band gap of width $2|k_z|$ in `eq:free-space-dispersion` (Figure 18(a), lines 966 and 972):
when $|k_0| < |k_z|$, no real in-plane wavevector $(k_x, k_y)$ solves
$k_x^2 + k_y^2 + k_z^2 = k_0^2$. -/
theorem freeSpaceDispersion_gap_empty {k₀ kz : ℝ} (hgap : |k₀| < |kz|) :
    ¬ ∃ kx ky : ℝ, kx ^ 2 + ky ^ 2 + kz ^ 2 = k₀ ^ 2 := by
  rintro ⟨kx, ky, h⟩
  have hsq : k₀ ^ 2 < kz ^ 2 := sq_lt_sq.mpr hgap
  nlinarith [sq_nonneg kx, sq_nonneg ky]

/-- Zero-index band edge of `eq:free-space-dispersion` (Figure 18(a), line 966): when
$k_z^2 = k_0^2$, the dispersion equation holds if and only if $k_x = 0$ and $k_y = 0$. -/
theorem freeSpaceDispersion_band_edge_iff {kx ky kz k₀ : ℝ} (h : kz ^ 2 = k₀ ^ 2) :
    kx ^ 2 + ky ^ 2 + kz ^ 2 = k₀ ^ 2 ↔ kx = 0 ∧ ky = 0 := by
  constructor
  · intro hdisp
    have hsum : kx ^ 2 + ky ^ 2 = 0 := by linarith
    have hkx : kx ^ 2 = 0 := by nlinarith [sq_nonneg kx, sq_nonneg ky]
    have hky : ky ^ 2 = 0 := by nlinarith [sq_nonneg kx, sq_nonneg ky]
    exact ⟨sq_eq_zero_iff.mp hkx, sq_eq_zero_iff.mp hky⟩
  · rintro ⟨rfl, rfl⟩
    simpa using h

/-- Absolute-value band-edge form of `freeSpaceDispersion_band_edge_iff`: when
$|k_0| = |k_z|$, $k_x^2 + k_y^2 + k_z^2 = k_0^2$ holds if and only if $k_x = 0$ and
$k_y = 0$. -/
theorem freeSpaceDispersion_band_edge_abs_iff {kx ky kz k₀ : ℝ} (h : |k₀| = |kz|) :
    kx ^ 2 + ky ^ 2 + kz ^ 2 = k₀ ^ 2 ↔ kx = 0 ∧ ky = 0 :=
  freeSpaceDispersion_band_edge_iff (by rw [← sq_abs kz, ← sq_abs k₀, h])

/-- Time-reversal symmetry of free-space out-of-plane propagation (`lines 973-974`, `line 1000`):
reversing $k_z \mapsto -k_z$ leaves `eq:free-space-dispersion` invariant while negating
`freeSpaceKzBianisotropy kz k₀` and exchanging the `ePlus3` and `eMinus3` zero-index conditions
for both circular polarizations. -/
theorem freeSpaceKz_timeReversal_flip (kx ky kz : ℝ) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) :
    (kx ^ 2 + ky ^ 2 + (-kz) ^ 2 = k₀ ^ 2 ↔ kx ^ 2 + ky ^ 2 + kz ^ 2 = k₀ ^ 2) ∧
      freeSpaceKzBianisotropy (-kz) k₀ = -freeSpaceKzBianisotropy kz k₀ ∧
      (bianisotropicZeroIndexCond ePlus3 1 Complex.I 1 1
          (freeSpaceKzBianisotropy (-kz) k₀) ↔
        bianisotropicZeroIndexCond eMinus3 1 Complex.I 1 1
          (freeSpaceKzBianisotropy kz k₀)) ∧
      (bianisotropicZeroIndexCond eMinus3 1 (-Complex.I) 1 1
          (freeSpaceKzBianisotropy (-kz) k₀) ↔
        bianisotropicZeroIndexCond ePlus3 1 (-Complex.I) 1 1
          (freeSpaceKzBianisotropy kz k₀)) := by
  refine ⟨by rw [neg_sq], ?_, ?_, ?_⟩
  · rw [freeSpaceKzBianisotropy_def, freeSpaceKzBianisotropy_def, neg_div, Complex.ofReal_neg,
      neg_smul]
  · rw [freeSpaceKz_ePlus3_zero_index_iff _ hk₀, freeSpaceKz_eMinus3_zero_index_iff _ hk₀]
    exact neg_inj
  · rw [freeSpaceKz_eMinus3_conj_zero_index_iff _ hk₀,
      freeSpaceKz_ePlus3_conj_zero_index_iff _ hk₀]
    exact neg_inj

end Papers.arxiv_2202_08643
