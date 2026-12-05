module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hojoo Lee, "Marginally trapped surfaces in ${\mathbb{L}}^{4}$ and three Weierstrass
representations", arXiv:2202.09800 (v1), https://arxiv.org/abs/2202.09800. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Geometry.PseudoRiemannian.SpacelikeSurface
public import PaperLib.Analysis.Complex.WirtingerPoincare
public import Papers.arxiv_2202_09800.IntegrableSystems
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# First and Second Weierstrass Representations for Marginally Trapped Surfaces in $\mathbb{L}^4$

Conformal Weierstrass representations of the first and second kinds for marginally trapped
surfaces in four-dimensional Lorentz--Minkowski space $\mathbb{R}_1^4$, together with their
induced conformal metrics, null Gauss map, intrinsic tension and mean curvature vectors,
translation equivalence, and classical reduction to Kobayashi maximal surfaces in $\mathbb{R}_1^3$.

## Main declarations

- `Papers.arxiv_2202_09800.firstKindG1`, `Papers.arxiv_2202_09800.firstKindG2`,
  `Papers.arxiv_2202_09800.weierstrassGaussMap`,
  `Papers.arxiv_2202_09800.exists_marginallyTrapped_firstKind`: first Weierstrass representation
  from `(g, P, Q)`.
- `Papers.arxiv_2202_09800.secondKindV1`, `Papers.arxiv_2202_09800.secondKindV2`,
  `Papers.arxiv_2202_09800.exists_marginallyTrapped_secondKind`,
  `Papers.arxiv_2202_09800.secondKind_patch_eq_firstKind_add_const`,
  `Papers.arxiv_2202_09800.kobayashi_maximal_reduction`: second Weierstrass representation
  from `(h, M, N)`, translation equivalence with the first kind, and Kobayashi reduction.

## Source correspondence

- `main.tex` (`arXiv:2202.09800v1`, Sections 4.1--4.2):
  , ,  (items (1)-(2)).
- All results are verified under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_09800

open scoped ComplexConjugate Topology
open Complex PseudoEuclidean Set

/-! ### 1. First Weierstrass Representation -/

section FirstWeierstrass

/-- First complex null generator `G₁(g) = (g⁻¹, i / g, 1, 1)` for the first Weierstrass
representation. -/
noncomputable def firstKindG1 (g : ℂ) : Fin 4 → ℂ := ![g⁻¹, I / g, 1, 1]

/-- Second complex null generator `G₂(g) = (g, -i g, -1, 1)` for the first Weierstrass
representation. -/
noncomputable def firstKindG2 (g : ℂ) : Fin 4 → ℂ := ![g, -I * g, -1, 1]

/-- Null Gauss map `N(g) = (2 Re g, 2 Im g, -1 + |g|², 1 + |g|²)` in `ℝ_1^4`. -/
def weierstrassGaussMap (g : ℂ) : Fin 4 → ℝ :=
  ![2 * g.re, 2 * g.im, -1 + Complex.normSq g, 1 + Complex.normSq g]

lemma firstKindG1_def : firstKindG1 = fun g : ℂ ↦ ![g⁻¹, I / g, 1, 1] := by rfl
lemma firstKindG2_def : firstKindG2 = fun g : ℂ ↦ ![g, -I * g, -1, 1] := by rfl
lemma weierstrassGaussMap_def : weierstrassGaussMap = fun g : ℂ ↦
    ![2 * g.re, 2 * g.im, -1 + Complex.normSq g, 1 + Complex.normSq g] := by rfl

@[simp, grind =] lemma firstKindG1_apply (g : ℂ) :
    firstKindG1 g = ![g⁻¹, I / g, 1, 1] := by rfl
@[simp, grind =] lemma firstKindG2_apply (g : ℂ) :
    firstKindG2 g = ![g, -I * g, -1, 1] := by rfl
@[simp, grind =] lemma weierstrassGaussMap_apply (g : ℂ) : weierstrassGaussMap g =
    ![2 * g.re, 2 * g.im, -1 + Complex.normSq g, 1 + Complex.normSq g] := by rfl

/-- The Gauss map `weierstrassGaussMap g` is null in `ℝ_1^4`: `⟨N, N⟩ = 0`. -/
theorem minkowski31Quad_weierstrassGaussMap (g : ℂ) :
    minkowski31Quad (weierstrassGaussMap g) = 0 := by
  simp only [minkowski31Quad_apply, weierstrassGaussMap_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons, Complex.normSq_apply]
  ring

/-- Nullity of `firstKindG1 g` under the complexified Minkowski quadratic form. -/
theorem complexMinkowski31Quad_firstKindG1 (g : ℂ) :
    complexMinkowski31Quad (firstKindG1 g) = 0 := by
  simp only [complexMinkowski31Quad_apply, firstKindG1_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons, div_pow, I_sq]
  ring

/-- Nullity of `firstKindG2 g` under the complexified Minkowski quadratic form. -/
theorem complexMinkowski31Quad_firstKindG2 (g : ℂ) :
    complexMinkowski31Quad (firstKindG2 g) = 0 := by
  simp only [complexMinkowski31Quad_apply, firstKindG2_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons]
  linear_combination (g ^ 2) * I_sq

/-- Mutual complex Minkowski orthogonality `⟨G₁(g), G₂(g)⟩ = 0` when `g ≠ 0`. -/
theorem complexMinkowski31Bilinear_firstKindG1_firstKindG2 {g : ℂ} (hg : g ≠ 0) :
    complexMinkowski31Bilinear (firstKindG1 g) (firstKindG2 g) = 0 := by
  simp only [complexMinkowski31Bilinear_apply, firstKindG1_apply, firstKindG2_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hg]
  ring_nf; rw [I_sq]; ring

/-- Hermitian Minkowski square `⟨G₁(g), conj G₁(g)⟩ = 2 / |g|²` when `g ≠ 0`. -/
theorem complexMinkowski31Bilinear_firstKindG1_conj {g : ℂ} (hg : g ≠ 0) :
    complexMinkowski31Bilinear (firstKindG1 g) (fun i ↦ conj (firstKindG1 g i)) =
      2 / (Complex.normSq g : ℂ) := by
  have hcg : conj g ≠ 0 := by rwa [ne_eq, map_eq_zero]
  simp only [complexMinkowski31Bilinear_apply, firstKindG1_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons, map_inv₀, map_div₀, conj_I, map_one]
  rw [← Complex.mul_conj g]
  field_simp [hg, hcg]
  ring_nf; rw [I_sq]; ring

/-- Mixed Hermitian Minkowski pairing `⟨G₁(g), conj G₂(g)⟩ = -2`. -/
theorem complexMinkowski31Bilinear_firstKindG1_conj_firstKindG2 (g : ℂ) :
    complexMinkowski31Bilinear (firstKindG1 g) (fun i ↦ conj (firstKindG2 g i)) = -2 := by
  by_cases hg : g = 0
  · subst hg; simp [complexMinkowski31Bilinear_apply]; norm_num
  · simp only [complexMinkowski31Bilinear_apply, firstKindG1_apply, firstKindG2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, map_mul, map_neg, conj_I, map_one]
    field_simp [hg]
    ring_nf; rw [I_sq]; ring

/-- Conjugated mixed Hermitian Minkowski pairing `⟨conj G₁(g), G₂(g)⟩ = -2`. -/
theorem complexMinkowski31Bilinear_conj_firstKindG1_firstKindG2 (g : ℂ) :
    complexMinkowski31Bilinear (fun i ↦ conj (firstKindG1 g i)) (firstKindG2 g) = -2 := by
  have h := congrArg (starRingEnd ℂ) (complexMinkowski31Bilinear_firstKindG1_conj_firstKindG2 g)
  have h' : complexMinkowski31Bilinear (fun i ↦ conj (firstKindG1 g i)) (firstKindG2 g) =
      conj (complexMinkowski31Bilinear (firstKindG1 g) (fun i ↦ conj (firstKindG2 g i))) := by
    simp [complexMinkowski31Bilinear_apply, map_add, map_sub, map_mul, mul_comm]
  rw [h', h]; simp only [map_neg, map_ofNat]

/-- Hermitian Minkowski square `⟨G₂(g), conj G₂(g)⟩ = 2 |g|²`. -/
theorem complexMinkowski31Bilinear_firstKindG2_conj (g : ℂ) :
    complexMinkowski31Bilinear (firstKindG2 g) (fun i ↦ conj (firstKindG2 g i)) =
      2 * (Complex.normSq g : ℂ) := by
  simp only [complexMinkowski31Bilinear_apply, firstKindG2_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons,
    Matrix.tail_cons, map_mul, map_neg, conj_I, map_one]
  rw [← Complex.mul_conj g]
  ring_nf; rw [I_sq]; ring

/-- Orthogonality `⟨G₁(g), N(g)⟩ = 0` when `g ≠ 0`. -/
theorem complexMinkowski31Bilinear_firstKindG1_weierstrassGaussMap {g : ℂ} (hg : g ≠ 0) :
    complexMinkowski31Bilinear (firstKindG1 g) (fun i ↦ (weierstrassGaussMap g i : ℂ)) = 0 := by
  simp only [complexMinkowski31Bilinear_apply, firstKindG1_apply, weierstrassGaussMap_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  have hgdec : (g.re : ℂ) + I * (g.im : ℂ) = g := by
    simpa [mul_comm] using Complex.re_add_im g
  push_cast
  field_simp [hg]
  linear_combination 2 * hgdec

/-- Orthogonality `⟨G₂(g), N(g)⟩ = 0` for all `g : ℂ`. -/
theorem complexMinkowski31Bilinear_firstKindG2_weierstrassGaussMap (g : ℂ) :
    complexMinkowski31Bilinear (firstKindG2 g) (fun i ↦ (weierstrassGaussMap g i : ℂ)) = 0 := by
  simp only [complexMinkowski31Bilinear_apply, firstKindG2_apply, weierstrassGaussMap_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  have hconj : (g.re : ℂ) - I * (g.im : ℂ) = conj g := by
    apply Complex.ext <;> simp
  push_cast
  rw [← Complex.mul_conj g]
  linear_combination 2 * g * hconj

/-- Identification of `p • G₁(g) + q • G₂(g)` with `weierstrassVecOfForms (q * g) (p / g) p q`. -/
theorem firstKindCombo_eq_weierstrassVecOfForms (g p q : ℂ) :
    p • firstKindG1 g + q • firstKindG2 g = weierstrassVecOfForms (q * g) (p / g) p q := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, firstKindG1_apply, firstKindG2_apply, weierstrassVecOfForms_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] <;> ring

/-- Conformality null condition `⟨p G₁(g) + q G₂(g), p G₁(g) + q G₂(g)⟩ = 0` when `g ≠ 0`. -/
theorem complexMinkowski31Quad_firstKindCombo {g : ℂ} (hg : g ≠ 0) (p q : ℂ) :
    complexMinkowski31Quad (p • firstKindG1 g + q • firstKindG2 g) = 0 := by
  rw [firstKindCombo_eq_weierstrassVecOfForms,
    complexMinkowski31Quad_weierstrassVecOfForms_eq_zero_iff]
  field_simp [hg]

/-- Hermitian Minkowski norm squared of `p • G₁(g) + q • G₂(g)` equals
`(2 / |g|²) |p - |g|² q|²` when `g ≠ 0`. -/
theorem complexMinkowski31NormSq_firstKindCombo {g : ℂ} (hg : g ≠ 0) (p q : ℂ) :
    complexMinkowski31NormSq (p • firstKindG1 g + q • firstKindG2 g) =
      2 / Complex.normSq g * Complex.normSq (p - (Complex.normSq g : ℂ) * q) := by
  have hns0 : g.re ^ 2 + g.im ^ 2 ≠ 0 := by
    have h := Complex.normSq_pos.mpr hg
    rw [Complex.normSq_apply] at h
    linarith [show g.re * g.re + g.im * g.im = g.re ^ 2 + g.im ^ 2 by ring]
  rw [firstKindCombo_eq_weierstrassVecOfForms, complexMinkowski31NormSq_apply]
  simp only [weierstrassVecOfForms_zero, weierstrassVecOfForms_one, weierstrassVecOfForms_two,
    weierstrassVecOfForms_three, map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul]
  have h01 : Complex.normSq (q * g + p / g) + Complex.normSq (q * g - p / g) =
      2 * Complex.normSq (q * g) + 2 * Complex.normSq (p / g) := by
    simp only [Complex.normSq_apply, add_re, add_im, sub_re, sub_im]; ring
  rw [h01, map_mul, map_div₀]
  simp only [Complex.normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  field_simp [hns0]
  ring

private lemma wirtingerDeriv_ofReal_comp_eq_realWirtingerZ {X : ℂ → Fin 4 → ℝ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z) (i : Fin 4) :
    TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 i =
      realWirtingerZ (fun w ↦ X w i) z := by
  have hXC : DifferentiableAt ℝ (fun w j ↦ (X w j : ℂ)) z :=
    differentiableAt_pi.mpr fun j ↦
      Complex.ofRealCLM.differentiableAt.comp z (differentiableAt_pi.mp hX j)
  rw [← wirtingerZ_def, wirtingerZ_pi_apply hXC i, wirtingerZ_ofReal]

private lemma wirtingerDeriv_add_const {X₀ : ℂ → Fin 4 → ℝ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hX₀ : ContDiffOn ℝ 2 X₀ Ω) (b : Fin 4 → ℝ) {z : ℂ} (hz : z ∈ Ω) :
    TauCeti.wirtingerDeriv (fun w j ↦ ((X₀ w + b) j : ℂ)) z 1 =
      TauCeti.wirtingerDeriv (fun w j ↦ (X₀ w j : ℂ)) z 1 := by
  let X : ℂ → Fin 4 → ℝ := fun w ↦ X₀ w + b
  have hX : ContDiffOn ℝ 2 X Ω := hX₀.add contDiffOn_const
  have hX₀d : DifferentiableAt ℝ X₀ z :=
    (hX₀.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
  have hXd : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
  ext i
  rw [wirtingerDeriv_ofReal_comp_eq_realWirtingerZ hXd i,
    wirtingerDeriv_ofReal_comp_eq_realWirtingerZ hX₀d i,
    realWirtingerZ_eq_fderiv, realWirtingerZ_eq_fderiv]
  have hfn : (fun w ↦ X w i) = fun w ↦ X₀ w i + b i := funext fun _ ↦ rfl
  rw [hfn, fderiv_add_const]

private lemma translate_patch_invariants {X₀ : ℂ → Fin 4 → ℝ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hX₀ : ContDiffOn ℝ 2 X₀ Ω) (hconf₀ : IsConformalSpacelikeOn minkowski31Sign Ω X₀)
    (hmt₀ : IsMarginallyTrappedOn minkowski31Sign Ω X₀) (b : Fin 4 → ℝ) :
    let X : ℂ → Fin 4 → ℝ := fun z ↦ X₀ z + b
    ContDiffOn ℝ 2 X Ω ∧
      IsConformalSpacelikeOn minkowski31Sign Ω X ∧
      IsMarginallyTrappedOn minkowski31Sign Ω X ∧
      (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
        TauCeti.wirtingerDeriv (fun w j ↦ (X₀ w j : ℂ)) z 1) ∧
      (∀ z, surfaceMetricE minkowski31Sign X z = surfaceMetricE minkowski31Sign X₀ z ∧
        surfaceTensionVec minkowski31Sign X z = surfaceTensionVec minkowski31Sign X₀ z ∧
        surfaceMeanCurvatureVec minkowski31Sign X z =
          surfaceMeanCurvatureVec minkowski31Sign X₀ z) := by
  dsimp only
  refine ⟨hX₀.add contDiffOn_const,
    (isConformalSpacelikeOn_affine_isometry_iff isCausalSignVec_minkowski31Sign
      isLorentz31Transformation_id b X₀ Ω).mpr hconf₀,
    (isMarginallyTrappedOn_affine_isometry_iff isCausalSignVec_minkowski31Sign
      isLorentz31Transformation_id b X₀ Ω).mpr hmt₀,
    fun z hz ↦ wirtingerDeriv_add_const hΩo hX₀ b hz, fun z ↦ ⟨?_, ?_, ?_⟩⟩
  · exact surfaceMetricE_affine_isometry isCausalSignVec_minkowski31Sign
      isLorentz31Transformation_id b X₀ z
  · exact surfaceTensionVec_affine_isometry isCausalSignVec_minkowski31Sign
      isLorentz31Transformation_id b X₀ z
  · exact surfaceMeanCurvatureVec_affine_isometry isCausalSignVec_minkowski31Sign
      isLorentz31Transformation_id b X₀ z

private lemma laplacian_pi_apply {X : ℂ → Fin 4 → ℝ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hX : ContDiffOn ℝ 2 X Ω) {z : ℂ} (hz : z ∈ Ω) (i : Fin 4) :
    (fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I) i =
      fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ X y i) w 1) z 1 +
        fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ X y i) w I) z I := by
  let proj : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hXz : ContDiffAt ℝ 2 X z := hX.contDiffAt (hΩo.mem_nhds hz)
  have hev : ∀ v : ℂ, (fun w ↦ fderiv ℝ (fun y ↦ X y i) w v) =ᶠ[𝓝 z]
      fun w ↦ proj (fderiv ℝ X w v) := fun v ↦
    Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) fun w hw ↦ by
      have hXw : DifferentiableAt ℝ X w :=
        (hX.contDiffAt (hΩo.mem_nhds hw)).differentiableAt (by decide)
      rw [show (fun y ↦ X y i) = proj ∘ X from rfl,
        (proj.hasFDerivAt.comp w hXw.hasFDerivAt).fderiv]; rfl
  have hcomp : ∀ v : ℂ, fderiv ℝ (fun w ↦ proj (fderiv ℝ X w v)) z v =
      proj (fderiv ℝ (fun w ↦ fderiv ℝ X w v) z v) := fun v ↦ by
    rw [show (fun w ↦ proj (fderiv ℝ X w v)) = proj ∘ fun w ↦ fderiv ℝ X w v from rfl,
      (proj.hasFDerivAt.comp z (hXz.hasFDerivAt_fderiv_apply le_rfl v)).fderiv,
      (hXz.hasFDerivAt_fderiv_apply le_rfl v).fderiv]; rfl
  simp only [Pi.add_apply]
  rw [(hev 1).fderiv_eq, (hev I).fderiv_eq, hcomp 1, hcomp I]; rfl

private lemma surfaceMetricE_eq_two_mul_normSq_wirtingerDeriv {X : ℂ → Fin 4 → ℝ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z)
    (hconf : complexMinkowski31Quad (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1) = 0) :
    surfaceMetricE minkowski31Sign X z =
      2 * complexMinkowski31NormSq (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1) := by
  have hEG := (complexMinkowski31Quad_wirtingerDeriv_eq_zero_iff hX).mp hconf
  have hre : (fun i ↦ (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 i).re) =
      (2⁻¹ : ℝ) • fderiv ℝ X z 1 := by
    ext i; simp [(wirtingerDeriv_ofReal_re_im hX i).1, div_eq_inv_mul]
  have him : (fun i ↦ (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 i).im) =
      (-(2⁻¹ : ℝ)) • fderiv ℝ X z I := by
    ext i; simp [(wirtingerDeriv_ofReal_re_im hX i).2, div_eq_inv_mul]
  have hnorm := complexMinkowski31NormSq_eq_re_add_im
    (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1)
  rw [hre, him, minkowski31Quad_smul, minkowski31Quad_smul, ← hEG.1] at hnorm
  rw [surfaceMetricE_apply, ← minkowski31Inner_def, ← minkowski31Quad_def]
  linarith

private lemma firstKind_E_contDiffOn {Ω : Set ℂ} (hΩo : IsOpen Ω) {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) :
    ContDiffOn ℝ 1
      (fun z ↦ realWirtingerZ P z • firstKindG1 (g z) + realWirtingerZ Q z • firstKindG2 (g z))
      Ω := by
  have hg_inv_holo : DifferentiableOn ℂ (fun z ↦ (g z)⁻¹) Ω :=
    hw.differentiableOn_g.inv fun _ hz ↦ hw.g_ne_zero hz
  have hg_R : ContDiffOn ℝ 1 g Ω :=
    (hw.differentiableOn_g.contDiffOn (n := 1) hΩo).restrict_scalars ℝ
  have hginv_R : ContDiffOn ℝ 1 (fun z ↦ (g z)⁻¹) Ω :=
    (hg_inv_holo.contDiffOn (n := 1) hΩo).restrict_scalars ℝ
  have hG1 : ContDiffOn ℝ 1 (fun z ↦ firstKindG1 (g z)) Ω := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact hginv_R
    · exact contDiffOn_const.mul hginv_R
    · exact contDiffOn_const
    · exact contDiffOn_const
  have hG2 : ContDiffOn ℝ 1 (fun z ↦ firstKindG2 (g z)) Ω := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i
    · exact hg_R
    · exact contDiffOn_const.mul hg_R
    · exact contDiffOn_const
    · exact contDiffOn_const
  exact ((contDiffOn_realWirtingerZ hΩo hw.contDiffOn_P).smul hG1).add
    ((contDiffOn_realWirtingerZ hΩo hw.contDiffOn_Q).smul hG2)

private lemma firstKind_E_wirtingerBarZ {Ω : Set ℂ} (hΩo : IsOpen Ω) {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) {z : ℂ} (hz : z ∈ Ω) :
    wirtingerBarZ
        (fun w ↦ realWirtingerZ P w • firstKindG1 (g w) + realWirtingerZ Q w • firstKindG2 (g w))
        z =
      realWirtingerZZBar Q z • (fun i ↦ (weierstrassGaussMap (g z) i : ℂ)) := by
  let E : ℂ → Fin 4 → ℂ := fun w ↦
    realWirtingerZ P w • firstKindG1 (g w) + realWirtingerZ Q w • firstKindG2 (g w)
  have hE1 : ContDiffOn ℝ 1 E Ω := firstKind_E_contDiffOn hΩo hw
  have hEz : DifferentiableAt ℝ E z :=
    (hE1.differentiableOn one_ne_zero).differentiableAt (hΩo.mem_nhds hz)
  have hgz_holo : DifferentiableAt ℂ g z := hw.differentiableOn_g.differentiableAt (hΩo.mem_nhds hz)
  have hginv_holo : DifferentiableAt ℂ (fun w ↦ (g w)⁻¹) z := hgz_holo.inv (hw.g_ne_zero hz)
  have hPz : DifferentiableAt ℝ (realWirtingerZ P) z :=
    ((contDiffOn_realWirtingerZ hΩo hw.contDiffOn_P).differentiableOn
      one_ne_zero).differentiableAt (hΩo.mem_nhds hz)
  have hQz : DifferentiableAt ℝ (realWirtingerZ Q) z :=
    ((contDiffOn_realWirtingerZ hΩo hw.contDiffOn_Q).differentiableOn
      one_ne_zero).differentiableAt (hΩo.mem_nhds hz)
  have hzz := hw.zzbar_eq hz
  have hre : ((2 * (g z).re : ℝ) : ℂ) = g z + conj (g z) := by
    push_cast; simpa [two_mul] using (Complex.add_conj (g z)).symm
  have him : ((2 * (g z).im : ℝ) : ℂ) = -I * (g z - conj (g z)) := by
    apply Complex.ext <;> simp; ring
  have hns : (Complex.normSq (g z) : ℂ) = g z * conj (g z) := (Complex.mul_conj (g z)).symm
  have hgz0 : g z ≠ 0 := hw.g_ne_zero hz
  have h0 : wirtingerBarZ E z 0 =
      (realWirtingerZZBar Q z • fun i ↦ (weierstrassGaussMap (g z) i : ℂ)) 0 := by
    have hb : wirtingerBarZ (fun w ↦ (g w)⁻¹ * realWirtingerZ P w + g w * realWirtingerZ Q w) z =
        (g z)⁻¹ * realWirtingerZZBar P z + g z * realWirtingerZZBar Q z := by
      rw [wirtingerBarZ_add ((hginv_holo.restrictScalars ℝ).fun_mul hPz)
          ((hgz_holo.restrictScalars ℝ).fun_mul hQz),
        wirtingerBarZ_mul_realWirtingerZ_of_differentiableAt hginv_holo hPz,
        wirtingerBarZ_mul_realWirtingerZ_of_differentiableAt hgz_holo hQz]
    have hfn : (fun w ↦ E w 0) =
        fun w ↦ (g w)⁻¹ * realWirtingerZ P w + g w * realWirtingerZ Q w :=
      funext fun w ↦ by simp [E, mul_comm]
    rw [wirtingerBarZ_pi_apply hEz 0, hfn, hb, hzz, hns]
    simp only [Pi.smul_apply, smul_eq_mul, weierstrassGaussMap_apply, Matrix.cons_val_zero]
    rw [hre]; field_simp [hgz0]; ring
  have h1 : wirtingerBarZ E z 1 =
      (realWirtingerZZBar Q z • fun i ↦ (weierstrassGaussMap (g z) i : ℂ)) 1 := by
    have hIginv : DifferentiableAt ℂ (fun w ↦ I * (g w)⁻¹) z := hginv_holo.const_mul I
    have hb : wirtingerBarZ
        (fun w ↦ (I * (g w)⁻¹) * realWirtingerZ P w + (-I * g w) * realWirtingerZ Q w) z =
        (I * (g z)⁻¹) * realWirtingerZZBar P z + (-I * g z) * realWirtingerZZBar Q z := by
      rw [wirtingerBarZ_add ((hIginv.restrictScalars ℝ).fun_mul hPz)
          (((hgz_holo.const_mul (-I)).restrictScalars ℝ).fun_mul hQz),
        wirtingerBarZ_mul_realWirtingerZ_of_differentiableAt hIginv hPz,
        wirtingerBarZ_mul_realWirtingerZ_of_differentiableAt (hgz_holo.const_mul (-I)) hQz]
    have hfn : (fun w ↦ E w 1) =
        fun w ↦ (I * (g w)⁻¹) * realWirtingerZ P w + (-I * g w) * realWirtingerZ Q w :=
      funext fun w ↦ by simp [E, div_eq_mul_inv, mul_comm]
    rw [wirtingerBarZ_pi_apply hEz 1, hfn, hb, hzz, hns]
    simp only [Pi.smul_apply, smul_eq_mul, weierstrassGaussMap_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [him]; field_simp [hgz0]; ring
  have h2 : wirtingerBarZ E z 2 =
      (realWirtingerZZBar Q z • fun i ↦ (weierstrassGaussMap (g z) i : ℂ)) 2 := by
    have hfn : (fun w ↦ E w 2) = fun w ↦ realWirtingerZ P w - realWirtingerZ Q w :=
      funext fun w ↦ by simp [E, sub_eq_add_neg]
    rw [wirtingerBarZ_pi_apply hEz 2, hfn, wirtingerBarZ_sub hPz hQz, wirtingerBarZ_realWirtingerZ,
      wirtingerBarZ_realWirtingerZ, hzz]
    simp only [Pi.smul_apply, smul_eq_mul, weierstrassGaussMap_apply, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast; ring
  have h3 : wirtingerBarZ E z 3 =
      (realWirtingerZZBar Q z • fun i ↦ (weierstrassGaussMap (g z) i : ℂ)) 3 := by
    have hfn : (fun w ↦ E w 3) = fun w ↦ realWirtingerZ P w + realWirtingerZ Q w :=
      funext fun w ↦ by simp [E]
    rw [wirtingerBarZ_pi_apply hEz 3, hfn, wirtingerBarZ_add hPz hQz, wirtingerBarZ_realWirtingerZ,
      wirtingerBarZ_realWirtingerZ, hzz]
    simp only [Pi.smul_apply, smul_eq_mul, weierstrassGaussMap_apply, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast; ring
  ext i
  fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3

/-- Geometric and metric properties of any `C^2` map `X : ℂ → Fin 4 → ℝ` on an open set `Ω`
satisfying the first Weierstrass equation `X_z = P_z G₁(g) + Q_z G₂(g)`. -/
theorem IsWeierstrassFirstKind.surface_properties {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {g : ℂ → ℂ} {P Q : ℂ → ℝ} (hw : IsWeierstrassFirstKind Ω g P Q) {X : ℂ → Fin 4 → ℝ}
    (hX : ContDiffOn ℝ 2 X Ω)
    (hXz : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
      realWirtingerZ P z • firstKindG1 (g z) + realWirtingerZ Q z • firstKindG2 (g z)) :
    IsConformalSpacelikeOn minkowski31Sign Ω X ∧
      IsMarginallyTrappedOn minkowski31Sign Ω X ∧
      (∀ z ∈ Ω, wirtingerBarZ (fun w ↦ TauCeti.wirtingerDeriv (fun y j ↦ (X y j : ℂ)) w 1) z =
        realWirtingerZZBar Q z • (fun i ↦ (weierstrassGaussMap (g z) i : ℂ))) ∧
      (∀ z ∈ Ω, fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I =
        (4 * (realWirtingerZZBar Q z).re) • weierstrassGaussMap (g z)) ∧
      (∀ z ∈ Ω, complexMinkowski31Bilinear (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1)
          (fun i ↦ (weierstrassGaussMap (g z) i : ℂ)) = 0 ∧
        minkowski31Quad (weierstrassGaussMap (g z)) = 0) ∧
      (∀ z ∈ Ω, surfaceMetricE minkowski31Sign X z =
          4 / Complex.normSq (g z) *
            Complex.normSq (realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z) ∧
        surfaceMetricG minkowski31Sign X z = surfaceMetricE minkowski31Sign X z ∧
        surfaceMetricF minkowski31Sign X z = 0) ∧
      (∀ z ∈ Ω, surfaceTensionVec minkowski31Sign X z =
          (4 * (realWirtingerZZBar Q z).re / surfaceMetricE minkowski31Sign X z) •
            weierstrassGaussMap (g z) ∧
        surfaceMeanCurvatureVec minkowski31Sign X z =
          (2 * (realWirtingerZZBar Q z).re / surfaceMetricE minkowski31Sign X z) •
            weierstrassGaussMap (g z)) := by
  let E : ℂ → Fin 4 → ℂ := fun w ↦
    realWirtingerZ P w • firstKindG1 (g w) + realWirtingerZ Q w • firstKindG2 (g w)
  have hXdiff : ∀ z ∈ Ω, DifferentiableAt ℝ X z := fun z hz ↦
    (hX.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
  have hnull : ∀ z ∈ Ω,
      complexMinkowski31Quad (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1) = 0 :=
    fun z hz ↦ by
      rw [hXz z hz]
      exact complexMinkowski31Quad_firstKindCombo (hw.g_ne_zero hz) _ _
  have hmet : ∀ z ∈ Ω, surfaceMetricE minkowski31Sign X z =
      4 / Complex.normSq (g z) *
        Complex.normSq (realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z) ∧
      surfaceMetricG minkowski31Sign X z = surfaceMetricE minkowski31Sign X z ∧
      surfaceMetricF minkowski31Sign X z = 0 := fun z hz ↦ by
    have hconf := isConformalPatchAt_iff.mp
      (isConformalPatchAt_minkowski31Sign_iff_wirtingerDeriv.mpr ⟨hXdiff z hz, hnull z hz⟩)
    have hE := surfaceMetricE_eq_two_mul_normSq_wirtingerDeriv (hXdiff z hz) (hnull z hz)
    rw [hXz z hz, complexMinkowski31NormSq_firstKindCombo (hw.g_ne_zero hz)] at hE
    exact ⟨by rw [hE]; ring, hconf.2.1.symm, hconf.2.2⟩
  have hEpos : ∀ z ∈ Ω, 0 < surfaceMetricE minkowski31Sign X z := fun z hz ↦ by
    rw [(hmet z hz).1]
    exact mul_pos (div_pos (by norm_num) (Complex.normSq_pos.mpr (hw.g_ne_zero hz)))
      (Complex.normSq_pos.mpr (hw.nondegenerate hz))
  have hconfOn : IsConformalSpacelikeOn minkowski31Sign Ω X :=
    isConformalSpacelikeOn_iff.mpr ⟨hX, fun z hz ↦
      ⟨isConformalPatchAt_minkowski31Sign_iff_wirtingerDeriv.mpr ⟨hXdiff z hz, hnull z hz⟩,
        hEpos z hz⟩⟩
  have hbar : ∀ z ∈ Ω,
      wirtingerBarZ (fun w ↦ TauCeti.wirtingerDeriv (fun y j ↦ (X y j : ℂ)) w 1) z =
        realWirtingerZZBar Q z • (fun i ↦ (weierstrassGaussMap (g z) i : ℂ)) := fun z hz ↦ by
    have hev : (fun w ↦ TauCeti.wirtingerDeriv (fun y j ↦ (X y j : ℂ)) w 1) =ᶠ[𝓝 z] E :=
      Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) hXz
    rw [wirtingerBarZ_congr_of_eventuallyEq hev]
    exact firstKind_E_wirtingerBarZ hΩo hw hz
  have hlap : ∀ z ∈ Ω, fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 +
      fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I =
      (4 * (realWirtingerZZBar Q z).re) • weierstrassGaussMap (g z) := fun z hz ↦ by
    have hXC_zz : ∀ i : Fin 4, realWirtingerZZBar (fun y ↦ X y i) z =
        realWirtingerZZBar Q z * (weierstrassGaussMap (g z) i : ℂ) := fun i ↦ by
      have hev : (fun w ↦ realWirtingerZ (fun y ↦ X y i) w) =ᶠ[𝓝 z] fun w ↦ E w i :=
        Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) fun w hw' ↦ by
          rw [← wirtingerDeriv_ofReal_comp_eq_realWirtingerZ (hXdiff w hw') i, hXz w hw']
      have hE1 : ContDiffOn ℝ 1 E Ω := firstKind_E_contDiffOn hΩo hw
      have hEz : DifferentiableAt ℝ E z :=
        (hE1.differentiableOn one_ne_zero).differentiableAt (hΩo.mem_nhds hz)
      rw [← wirtingerBarZ_realWirtingerZ, wirtingerBarZ_congr_of_eventuallyEq hev,
        ← wirtingerBarZ_pi_apply hEz i]
      exact congrFun (firstKind_E_wirtingerBarZ hΩo hw hz) i
    ext i
    have hXi : ContDiffAt ℝ 2 (fun y ↦ X y i) z :=
      (contDiffOn_pi.mp hX i).contDiffAt (hΩo.mem_nhds hz)
    rw [laplacian_pi_apply hΩo hX hz i, ← four_mul_realWirtingerZZBar_re hXi, hXC_zz i,
      mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hmt : IsMarginallyTrappedOn minkowski31Sign Ω X :=
    (isMarginallyTrappedOn_iff_of_isConformalSpacelikeOn hΩo hconfOn).mpr fun z hz ↦ by
      rw [hlap z hz, signedInner_smul_left, signedInner_smul_right, ← minkowski31Inner_def,
        ← minkowski31Quad_def, minkowski31Quad_weierstrassGaussMap, mul_zero, mul_zero]
  have horth : ∀ z ∈ Ω, complexMinkowski31Bilinear
      (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1)
      (fun i ↦ (weierstrassGaussMap (g z) i : ℂ)) = 0 ∧
      minkowski31Quad (weierstrassGaussMap (g z)) = 0 := fun z hz ↦ by
    refine ⟨?_, minkowski31Quad_weierstrassGaussMap (g z)⟩
    rw [hXz z hz]
    simp only [complexMinkowski31Bilinear_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := complexMinkowski31Bilinear_firstKindG1_weierstrassGaussMap (hw.g_ne_zero hz)
    have h2 := complexMinkowski31Bilinear_firstKindG2_weierstrassGaussMap (g z)
    simp only [complexMinkowski31Bilinear_apply] at h1 h2
    linear_combination realWirtingerZ P z * h1 + realWirtingerZ Q z * h2
  have hτH : ∀ z ∈ Ω, surfaceTensionVec minkowski31Sign X z =
      (4 * (realWirtingerZZBar Q z).re / surfaceMetricE minkowski31Sign X z) •
        weierstrassGaussMap (g z) ∧
      surfaceMeanCurvatureVec minkowski31Sign X z =
        (2 * (realWirtingerZZBar Q z).re / surfaceMetricE minkowski31Sign X z) •
          weierstrassGaussMap (g z) := fun z hz ↦ by
    have hτ := surfaceTensionVec_eq_inv_smul_laplacian_of_conformal hΩo hX
      (fun w hw' ↦ (isConformalSpacelikeOn_iff.mp hconfOn).2 w hw' |>.1) hz (hEpos z hz)
    rw [hlap z hz, smul_smul, ← div_eq_inv_mul] at hτ
    refine ⟨hτ, ?_⟩
    rw [surfaceMeanCurvatureVec_def, hτ, smul_smul]
    congr 1; ring
  exact ⟨hconfOn, hmt, hbar, hlap, horth, hmet, hτH⟩

/-- **First Weierstrass representation for marginally trapped surfaces in `ℝ_1^4`.**
Given Weierstrass data `(g, P, Q)` of the first kind on a simply connected open domain `Ω ⊆ ℂ`,
there exists a `C^2` conformal spacelike marginally trapped immersion `X : Ω → ℝ_1^4` solving
`X_z = P_z G₁(g) + Q_z G₂(g)` and `X_{z\bar z} = Q_{z\bar z} N(g)` with `x₃ = P - Q` and
`x₄ = P + Q` up to additive constants, null Gauss map `N(g)`, induced conformal metric
`4 |g|⁻² |P_z - |g|² Q_z|² |dz|²`, and tension and mean curvature vectors collinear with `N(g)`. -/
theorem exists_marginallyTrapped_firstKind {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {g : ℂ → ℂ} {P Q : ℂ → ℝ}
    (hw : IsWeierstrassFirstKind Ω g P Q) :
    ∃ X : ℂ → Fin 4 → ℝ,
      ContDiffOn ℝ 2 X Ω ∧
      IsConformalSpacelikeOn minkowski31Sign Ω X ∧
      IsMarginallyTrappedOn minkowski31Sign Ω X ∧
      (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
        realWirtingerZ P z • firstKindG1 (g z) + realWirtingerZ Q z • firstKindG2 (g z)) ∧
      (∀ z ∈ Ω, wirtingerBarZ (fun w ↦ TauCeti.wirtingerDeriv (fun y j ↦ (X y j : ℂ)) w 1) z =
        realWirtingerZZBar Q z • (fun i ↦ (weierstrassGaussMap (g z) i : ℂ))) ∧
      (∀ z ∈ Ω, fderiv ℝ (fun w ↦ fderiv ℝ X w 1) z 1 + fderiv ℝ (fun w ↦ fderiv ℝ X w I) z I =
        (4 * (realWirtingerZZBar Q z).re) • weierstrassGaussMap (g z)) ∧
      (∃ c3 c4 : ℝ, (∀ z ∈ Ω, X z 2 = P z - Q z + c3) ∧ (∀ z ∈ Ω, X z 3 = P z + Q z + c4)) ∧
      (∀ z ∈ Ω, complexMinkowski31Bilinear (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1)
          (fun i ↦ (weierstrassGaussMap (g z) i : ℂ)) = 0 ∧
        minkowski31Quad (weierstrassGaussMap (g z)) = 0) ∧
      (∀ z ∈ Ω, surfaceMetricE minkowski31Sign X z =
          4 / Complex.normSq (g z) *
            Complex.normSq (realWirtingerZ P z - (Complex.normSq (g z) : ℂ) * realWirtingerZ Q z) ∧
        surfaceMetricG minkowski31Sign X z = surfaceMetricE minkowski31Sign X z ∧
        surfaceMetricF minkowski31Sign X z = 0) ∧
      (∀ z ∈ Ω, surfaceTensionVec minkowski31Sign X z =
          (4 * (realWirtingerZZBar Q z).re / surfaceMetricE minkowski31Sign X z) •
            weierstrassGaussMap (g z) ∧
        surfaceMeanCurvatureVec minkowski31Sign X z =
          (2 * (realWirtingerZZBar Q z).re / surfaceMetricE minkowski31Sign X z) •
            weierstrassGaussMap (g z)) := by
  let E : ℂ → Fin 4 → ℂ := fun w ↦
    realWirtingerZ P w • firstKindG1 (g w) + realWirtingerZ Q w • firstKindG2 (g w)
  have hreal : ∀ z ∈ Ω, ∀ i : Fin 4, (wirtingerBarZ (fun w ↦ E w i) z).im = 0 := fun z hz i ↦ by
    have hE1 : ContDiffOn ℝ 1 E Ω := firstKind_E_contDiffOn hΩo hw
    have hEz : DifferentiableAt ℝ E z :=
      (hE1.differentiableOn one_ne_zero).differentiableAt (hΩo.mem_nhds hz)
    have hQz2 : ContDiffAt ℝ 2 Q z := hw.contDiffOn_Q.contDiffAt (hΩo.mem_nhds hz)
    rw [← wirtingerBarZ_pi_apply hEz i, firstKind_E_wirtingerBarZ hΩo hw hz]
    simp only [Pi.smul_apply, smul_eq_mul, mul_im, ofReal_re, ofReal_im,
      realWirtingerZZBar_im_eq_zero hQz2]; ring
  obtain ⟨X, hX, hXE⟩ := exists_contDiffOn_pi_realWirtingerZ_eq hΩo hΩs
    (firstKind_E_contDiffOn hΩo hw) hreal
  have hXz : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = E z := fun z hz ↦ by
    have hXd : DifferentiableAt ℝ X z :=
      (hX.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
    ext i
    rw [wirtingerDeriv_ofReal_comp_eq_realWirtingerZ hXd i, (hXE z hz i).1]
  have hprops := hw.surface_properties hΩo hX hXz
  have hΩc : IsPreconnected Ω := hΩs.isPathConnected.isConnected.isPreconnected
  have hP_diff : DifferentiableOn ℝ P Ω := hw.contDiffOn_P.differentiableOn (by decide)
  have hQ_diff : DifferentiableOn ℝ Q Ω := hw.contDiffOn_Q.differentiableOn (by decide)
  have hX_diff : DifferentiableOn ℝ X Ω := hX.differentiableOn (by decide)
  have hc3 : ∃ c3 : ℝ, ∀ z ∈ Ω, X z 2 = P z - Q z + c3 := by
    refine eq_add_const_of_realWirtingerZ_eq hΩo hΩc (differentiableOn_pi.mp hX_diff 2)
      (hP_diff.sub hQ_diff) fun z hz ↦ ?_
    rw [(hXE z hz 2).1, realWirtingerZ_sub (hP_diff.differentiableAt (hΩo.mem_nhds hz))
      (hQ_diff.differentiableAt (hΩo.mem_nhds hz))]
    simp [sub_eq_add_neg]
  have hc4 : ∃ c4 : ℝ, ∀ z ∈ Ω, X z 3 = P z + Q z + c4 := by
    refine eq_add_const_of_realWirtingerZ_eq hΩo hΩc (differentiableOn_pi.mp hX_diff 3)
      (hP_diff.add hQ_diff) fun z hz ↦ ?_
    rw [(hXE z hz 3).1, realWirtingerZ_add (hP_diff.differentiableAt (hΩo.mem_nhds hz))
      (hQ_diff.differentiableAt (hΩo.mem_nhds hz))]
    simp
  rcases hc3 with ⟨c3, hc3⟩; rcases hc4 with ⟨c4, hc4⟩
  exact ⟨X, hX, hprops.1, hprops.2.1, hXz, hprops.2.2.1, hprops.2.2.2.1, ⟨c3, c4, hc3, hc4⟩,
    hprops.2.2.2.2.1, hprops.2.2.2.2.2.1, hprops.2.2.2.2.2.2⟩

/-- Minkowski orthogonality `⟨dX_z(v), N(g(z))⟩ = 0` of tangent vectors to the null Gauss map. -/
theorem IsWeierstrassFirstKind.minkowski31Inner_fderiv_weierstrassGaussMap {Ω : Set ℂ}
    (hΩo : IsOpen Ω) {g : ℂ → ℂ} {P Q : ℂ → ℝ} (hw : IsWeierstrassFirstKind Ω g P Q)
    {X : ℂ → Fin 4 → ℝ} (hX : ContDiffOn ℝ 2 X Ω)
    (hXz : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
      realWirtingerZ P z • firstKindG1 (g z) + realWirtingerZ Q z • firstKindG2 (g z)) :
    ∀ z ∈ Ω, ∀ v : ℂ, minkowski31Inner (fderiv ℝ X z v) (weierstrassGaussMap (g z)) = 0 := by
  have horth := (hw.surface_properties hΩo hX hXz).2.2.2.2.1
  intro z hz v
  have hXd : DifferentiableAt ℝ X z :=
    (hX.contDiffAt (hΩo.mem_nhds hz)).differentiableAt (by decide)
  have hre := congrArg Complex.re (horth z hz).1
  have him := congrArg Complex.im (horth z hz).1
  simp only [complexMinkowski31Bilinear_apply, add_re, sub_re, mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero, add_im, sub_im, mul_im, zero_add, zero_re, zero_im,
    (wirtingerDeriv_ofReal_re_im hXd _).1, (wirtingerDeriv_ofReal_re_im hXd _).2] at hre him
  have hv : fderiv ℝ X z v = v.re • fderiv ℝ X z 1 + v.im • fderiv ℝ X z I := by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by simp [Complex.real_smul]]
    rw [map_add, map_smul, map_smul]
  rw [hv, minkowski31Inner_def, signedInner_add_left, signedInner_smul_left, signedInner_smul_left,
    ← minkowski31Inner_def, ← minkowski31Inner_def, minkowski31Inner_apply, minkowski31Inner_apply]
  linear_combination 2 * v.re * hre - 2 * v.im * him

/-- On a preconnected open set `Ω ⊆ ℂ`, `P_z = 0` throughout `Ω` iff `P` is constant on `Ω`. -/
theorem realWirtingerZ_eq_zero_iff_const {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {M : ℂ → ℝ} (hM : DifferentiableOn ℝ M Ω) :
    (∀ z ∈ Ω, realWirtingerZ M z = 0) ↔ ∃ c : ℝ, ∀ z ∈ Ω, M z = c := by
  refine ⟨fun hMz ↦ ?_, fun ⟨c, hc⟩ z hz ↦ ?_⟩
  · obtain ⟨c, hc⟩ := eq_add_const_of_realWirtingerZ_eq hΩo hΩc hM (differentiableOn_const (0 : ℝ))
      fun z hz ↦ by simp [hMz z hz]
    exact ⟨c, fun z hz ↦ by simpa using hc z hz⟩
  · rw [realWirtingerZ_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) hc),
      realWirtingerZ_const]

end FirstWeierstrass

/-! ### 2. Second Weierstrass Representation and Kobayashi Reduction -/

section SecondWeierstrass

/-- First complex generator `V₁(h) = (1, -i, -h, h)` for the second Weierstrass
representation. -/
def secondKindV1 (h : ℂ) : Fin 4 → ℂ := ![1, -I, -h, h]

/-- Second complex generator `V₂(h) = (0, i h, (1 + h²)/2, (1 - h²)/2)` for the second
Weierstrass representation. -/
noncomputable def secondKindV2 (h : ℂ) : Fin 4 → ℂ :=
  ![0, I * h, (1 + h ^ 2) / 2, (1 - h ^ 2) / 2]

lemma secondKindV1_def : secondKindV1 = fun h : ℂ ↦ ![1, -I, -h, h] := by rfl
lemma secondKindV2_def :
    secondKindV2 = fun h : ℂ ↦ ![0, I * h, (1 + h ^ 2) / 2, (1 - h ^ 2) / 2] := by rfl

@[simp, grind =] lemma secondKindV1_apply (h : ℂ) :
    secondKindV1 h = ![1, -I, -h, h] := by rfl
@[simp, grind =] lemma secondKindV2_apply (h : ℂ) :
    secondKindV2 h = ![0, I * h, (1 + h ^ 2) / 2, (1 - h ^ 2) / 2] := by rfl

/-- Linear frame transformation relating `(G₁(h⁻¹), G₂(h⁻¹))` to `(V₁(h), V₂(h))`. -/
theorem firstKindCombo_inv_eq_secondKindCombo {h m n : ℂ} (hh : h ≠ 0) :
    (n / 2) • firstKindG1 h⁻¹ + (h * m - h ^ 2 / 2 * n) • firstKindG2 h⁻¹ =
      m • secondKindV1 h + n • secondKindV2 h := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, firstKindG1_apply, firstKindG2_apply, secondKindV1_apply, secondKindV2_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons]
  · field_simp [hh]; ring
  · field_simp [hh]; ring
  · ring
  · ring

/-- **Second Weierstrass representation for marginally trapped surfaces in `ℝ_1^4`.**
Given Weierstrass data `(h, M, N)` of the second kind on a simply connected open domain `Ω ⊆ ℂ`,
there exists a `C^2` conformal spacelike marginally trapped immersion `X : Ω → ℝ_1^4` solving
`X_z = M_z V₁(h) + N_z V₂(h)` with `x₁ = M` and `x₃ + x₄ = N` up to additive constants,
induced conformal metric `4 |M_z - (Re h) N_z|² |dz|²`, and tension and mean curvature vectors
collinear with `N(h⁻¹)`. -/
theorem exists_marginallyTrapped_secondKind {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩs : IsSimplyConnected Ω) {h : ℂ → ℂ} {M N : ℂ → ℝ}
    (hw : IsWeierstrassSecondKind Ω h M N) :
    ∃ X : ℂ → Fin 4 → ℝ,
      ContDiffOn ℝ 2 X Ω ∧
      IsConformalSpacelikeOn minkowski31Sign Ω X ∧
      IsMarginallyTrappedOn minkowski31Sign Ω X ∧
      (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
        realWirtingerZ M z • secondKindV1 (h z) + realWirtingerZ N z • secondKindV2 (h z)) ∧
      (∃ c1 c34 : ℝ, (∀ z ∈ Ω, X z 0 = M z + c1) ∧
        (∀ z ∈ Ω, X z 2 + X z 3 = N z + c34)) ∧
      (∀ z ∈ Ω, complexMinkowski31Bilinear (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1)
          (fun i ↦ (weierstrassGaussMap (h z)⁻¹ i : ℂ)) = 0) ∧
      (∀ z ∈ Ω, surfaceMetricE minkowski31Sign X z =
          4 * Complex.normSq (realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z) ∧
        surfaceMetricG minkowski31Sign X z = surfaceMetricE minkowski31Sign X z ∧
        surfaceMetricF minkowski31Sign X z = 0) ∧
      (∀ z ∈ Ω, surfaceTensionVec minkowski31Sign X z =
          (2 * Complex.normSq (h z) * (realWirtingerZZBar N z).re /
            surfaceMetricE minkowski31Sign X z) • weierstrassGaussMap (h z)⁻¹ ∧
        surfaceMeanCurvatureVec minkowski31Sign X z =
          (Complex.normSq (h z) * (realWirtingerZZBar N z).re /
            surfaceMetricE minkowski31Sign X z) • weierstrassGaussMap (h z)⁻¹) := by
  obtain ⟨Q, hQ, hQz, hw1, hid⟩ := exists_firstKind_of_secondKind hΩo hΩs hw
  obtain ⟨X, hX, hconf, hmt, hXz, -, -, -, horth, hmet, hτH⟩ :=
    exists_marginallyTrapped_firstKind hΩo hΩs hw1
  have hXz2 : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
      realWirtingerZ M z • secondKindV1 (h z) + realWirtingerZ N z • secondKindV2 (h z) :=
    fun z hz ↦ by
      rw [hXz z hz, realWirtingerZ_div_const, ofReal_ofNat, hQz z hz,
        firstKindCombo_inv_eq_secondKindCombo (hw.h_ne_zero hz)]
  have hΩc : IsPreconnected Ω := hΩs.isPathConnected.isConnected.isPreconnected
  have hX_diff : DifferentiableOn ℝ X Ω := hX.differentiableOn (by decide)
  have hM_diff : DifferentiableOn ℝ M Ω := hw.contDiffOn_M.differentiableOn (by decide)
  have hN_diff : DifferentiableOn ℝ N Ω := hw.contDiffOn_N.differentiableOn (by decide)
  have hc1 : ∃ c1 : ℝ, ∀ z ∈ Ω, X z 0 = M z + c1 := by
    refine eq_add_const_of_realWirtingerZ_eq hΩo hΩc (differentiableOn_pi.mp hX_diff 0)
      hM_diff fun z hz ↦ ?_
    rw [← wirtingerDeriv_ofReal_comp_eq_realWirtingerZ (hX_diff.differentiableAt (hΩo.mem_nhds hz))
      0, hXz2 z hz]
    simp
  have hc34 : ∃ c34 : ℝ, ∀ z ∈ Ω, X z 2 + X z 3 = N z + c34 := by
    refine eq_add_const_of_realWirtingerZ_eq hΩo hΩc
      ((differentiableOn_pi.mp hX_diff 2).add (differentiableOn_pi.mp hX_diff 3))
      hN_diff fun z hz ↦ ?_
    have hXd : DifferentiableAt ℝ X z := hX_diff.differentiableAt (hΩo.mem_nhds hz)
    have hX2 := (differentiableAt_pi.mp hXd 2)
    have hX3 := (differentiableAt_pi.mp hXd 3)
    rw [realWirtingerZ_add hX2 hX3,
      ← wirtingerDeriv_ofReal_comp_eq_realWirtingerZ hXd 2,
      ← wirtingerDeriv_ofReal_comp_eq_realWirtingerZ hXd 3, hXz2 z hz]
    simp; ring
  have hmet2 : ∀ z ∈ Ω, surfaceMetricE minkowski31Sign X z =
      4 * Complex.normSq (realWirtingerZ M z - ((h z).re : ℂ) * realWirtingerZ N z) ∧
      surfaceMetricG minkowski31Sign X z = surfaceMetricE minkowski31Sign X z ∧
      surfaceMetricF minkowski31Sign X z = 0 := fun z hz ↦ by
    rcases hmet z hz with ⟨hE, hG, hF⟩
    refine ⟨?_, hG, hF⟩
    have hns_inv : Complex.normSq (h z)⁻¹ = (Complex.normSq (h z))⁻¹ := map_inv₀ _ (h z)
    have hns_conj : Complex.normSq ((conj ((h z)⁻¹))⁻¹) = Complex.normSq (h z) := by simp
    have hsq := congrArg Complex.normSq (hid z hz)
    rw [map_mul, hns_conj, Complex.normSq_neg] at hsq
    have hdiv : 4 / Complex.normSq (h z)⁻¹ = 4 * Complex.normSq (h z) := by
      rw [hns_inv, div_inv_eq_mul]
    rw [hE, hdiv, mul_assoc, hsq]
  have hQzz : ∀ z ∈ Ω, realWirtingerZZBar Q z =
      ((Complex.normSq (h z) / 2 : ℝ) : ℂ) * realWirtingerZZBar N z := fun z hz ↦ by
    have hw1_zz := hw1.zzbar_eq hz
    rw [realWirtingerZZBar_div_const, ofReal_ofNat, map_inv₀, ofReal_inv] at hw1_zz
    have hns0 : (Complex.normSq (h z) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Complex.normSq_pos.mpr (hw.h_ne_zero hz)).ne'
    rw [ofReal_div, ofReal_ofNat]
    have hw1_zz' : realWirtingerZZBar N z * (Complex.normSq (h z) : ℂ) =
        2 * realWirtingerZZBar Q z := by
      field_simp [hns0] at hw1_zz; exact hw1_zz
    calc realWirtingerZZBar Q z = (2 * realWirtingerZZBar Q z) / 2 := by ring
      _ = (realWirtingerZZBar N z * (Complex.normSq (h z) : ℂ)) / 2 := by rw [hw1_zz']
      _ = (Complex.normSq (h z) : ℂ) / 2 * realWirtingerZZBar N z := by ring
  have hτH2 : ∀ z ∈ Ω, surfaceTensionVec minkowski31Sign X z =
      (2 * Complex.normSq (h z) * (realWirtingerZZBar N z).re /
        surfaceMetricE minkowski31Sign X z) • weierstrassGaussMap (h z)⁻¹ ∧
      surfaceMeanCurvatureVec minkowski31Sign X z =
        (Complex.normSq (h z) * (realWirtingerZZBar N z).re /
          surfaceMetricE minkowski31Sign X z) • weierstrassGaussMap (h z)⁻¹ := fun z hz ↦ by
    rcases hτH z hz with ⟨hτ, hH⟩
    have hqre : (realWirtingerZZBar Q z).re =
        Complex.normSq (h z) / 2 * (realWirtingerZZBar N z).re := by
      rw [hQzz z hz, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [hqre] at hτ hH
    refine ⟨?_, ?_⟩
    · convert hτ using 2; ring
    · convert hH using 2; ring
  rcases hc1 with ⟨c1, hc1⟩; rcases hc34 with ⟨c34, hc34⟩
  exact ⟨X, hX, hconf, hmt, hXz2, ⟨c1, c34, hc1, hc34⟩, fun z hz ↦ (horth z hz).1, hmet2, hτH2⟩

/-- **Translation equivalence between first-kind and second-kind patches.**
If `(h, M, N)` and `(g, P, Q)` satisfy `g = h⁻¹`, `P = N / 2`, and `Q_z = h M_z - (h² / 2) N_z`
on a preconnected open domain `Ω`, then any two real-differentiable patches `X₂` and `X₁`
solving the second-kind and first-kind `∂_z X` equations on `Ω` differ by a constant vector. -/
theorem secondKind_patch_eq_firstKind_add_const {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {h g : ℂ → ℂ} {M N P Q : ℂ → ℝ} {X₂ X₁ : ℂ → Fin 4 → ℝ}
    (hh0 : ∀ z ∈ Ω, h z ≠ 0) (hg : ∀ z ∈ Ω, g z = (h z)⁻¹) (hP : ∀ z ∈ Ω, P z = N z / 2)
    (hQz : ∀ z ∈ Ω, realWirtingerZ Q z =
      h z * realWirtingerZ M z - h z ^ 2 / 2 * realWirtingerZ N z)
    (hX₂ : DifferentiableOn ℝ X₂ Ω) (hX₁ : DifferentiableOn ℝ X₁ Ω)
    (hX₂z : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X₂ w j : ℂ)) z 1 =
      realWirtingerZ M z • secondKindV1 (h z) + realWirtingerZ N z • secondKindV2 (h z))
    (hX₁z : ∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X₁ w j : ℂ)) z 1 =
      realWirtingerZ P z • firstKindG1 (g z) + realWirtingerZ Q z • firstKindG2 (g z)) :
    ∃ c : Fin 4 → ℝ, ∀ z ∈ Ω, X₂ z = X₁ z + c := by
  refine eq_add_const_pi_of_realWirtingerZ_eq hΩo hΩc hX₂ hX₁ fun z hz i ↦ ?_
  have hPz : realWirtingerZ P z = realWirtingerZ N z / 2 := by
    have hev : P =ᶠ[𝓝 z] fun w ↦ N w / 2 := Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) hP
    rw [realWirtingerZ_congr_of_eventuallyEq hev, realWirtingerZ_div_const, ofReal_ofNat]
  rw [← wirtingerDeriv_ofReal_comp_eq_realWirtingerZ (hX₂.differentiableAt (hΩo.mem_nhds hz)) i,
    ← wirtingerDeriv_ofReal_comp_eq_realWirtingerZ (hX₁.differentiableAt (hΩo.mem_nhds hz)) i,
    hX₂z z hz, hX₁z z hz, hg z hz, hPz, hQz z hz,
    firstKindCombo_inv_eq_secondKindCombo (hh0 z hz)]

/-- On an open domain `Ω`, holomorphicity of `N_z` for a `C^2` real function `N` is equivalent
to vanishing of `N_{z\bar z}` (harmonicity of `N`). -/
theorem differentiableOn_realWirtingerZ_iff_zzbar_eq_zero {Ω : Set ℂ} (hΩo : IsOpen Ω)
    {N : ℂ → ℝ} (hN : ContDiffOn ℝ 2 N Ω) :
    DifferentiableOn ℂ (realWirtingerZ N) Ω ↔ ∀ z ∈ Ω, realWirtingerZZBar N z = 0 := by
  have hNd : DifferentiableOn ℝ (realWirtingerZ N) Ω :=
    (contDiffOn_realWirtingerZ hΩo hN).differentiableOn one_ne_zero
  simpa only [wirtingerBarZ_realWirtingerZ] using
    differentiableOn_complex_iff_wirtingerBarZ_eq_zero hΩo hNd

/-- Any holomorphic nonzero `h` with `Re h ≠ 0`, any constant `c : ℝ`, and any harmonic `C^2`
potential `N` with `N_z ≠ 0` form Weierstrass data of the second kind. -/
theorem isWeierstrassSecondKind_const_of_harmonic {Ω : Set ℂ} {h : ℂ → ℂ} {c : ℝ} {N : ℂ → ℝ}
    (hh : DifferentiableOn ℂ h Ω) (hh0 : ∀ z ∈ Ω, h z ≠ 0) (hre : ∀ z ∈ Ω, (h z).re ≠ 0)
    (hN : ContDiffOn ℝ 2 N Ω) (hN_harm : ∀ z ∈ Ω, realWirtingerZZBar N z = 0)
    (hNz : ∀ z ∈ Ω, realWirtingerZ N z ≠ 0) :
    IsWeierstrassSecondKind Ω h (fun _ ↦ c) N := by
  refine isWeierstrassSecondKind_iff.mpr ⟨hh, hh0, contDiffOn_const, hN, fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · simp [hN_harm z hz]
  · simp [ofReal_ne_zero.mpr (hre z hz), hNz z hz]

/-- **Kobayashi reduction of the second Weierstrass representation to maximal surfaces in
`ℝ_1^3 = ℝ_1^4 ∩ {x₁ = 0}`.**
When `M_z = 0` throughout a simply connected open domain `Ω`, `M` is constant, `N_z` is
holomorphic (equivalently `N` is harmonic), and the surface translates into `{x₁ = 0}` as a
conformal maximal surface (`τ = H = 0`) with `X_z = N_z V₂(h)` and induced metric
`4 (Re h)² |N_z|² |dz|²`. -/
theorem kobayashi_maximal_reduction {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩs : IsSimplyConnected Ω)
    {h : ℂ → ℂ} {M N : ℂ → ℝ} (hw : IsWeierstrassSecondKind Ω h M N)
    (hMz : ∀ z ∈ Ω, realWirtingerZ M z = 0) :
    (∃ c : ℝ, ∀ z ∈ Ω, M z = c) ∧
      DifferentiableOn ℂ (realWirtingerZ N) Ω ∧
      (∀ z ∈ Ω, realWirtingerZZBar N z = 0) ∧
      ∃ X : ℂ → Fin 4 → ℝ,
        ContDiffOn ℝ 2 X Ω ∧
        IsConformalSpacelikeOn minkowski31Sign Ω X ∧
        IsMarginallyTrappedOn minkowski31Sign Ω X ∧
        (∀ z ∈ Ω, X z 0 = 0) ∧
        (∀ z ∈ Ω, TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 =
          realWirtingerZ N z • secondKindV2 (h z)) ∧
        (∀ z ∈ Ω, surfaceTensionVec minkowski31Sign X z = 0 ∧
          surfaceMeanCurvatureVec minkowski31Sign X z = 0) ∧
        (∀ z ∈ Ω, surfaceMetricE minkowski31Sign X z =
          4 * (h z).re ^ 2 * Complex.normSq (realWirtingerZ N z)) := by
  have hΩc : IsPreconnected Ω := hΩs.isPathConnected.isConnected.isPreconnected
  have hc :=
    (realWirtingerZ_eq_zero_iff_const hΩo hΩc
      (hw.contDiffOn_M.differentiableOn (by decide))).mp hMz
  have hre0 : ∀ z ∈ Ω, (h z).re ≠ 0 := fun z hz h0 ↦ by
    have hnd := hw.nondegenerate hz
    simp [hMz z hz, h0] at hnd
  have hN_harm : ∀ z ∈ Ω, realWirtingerZZBar N z = 0 := fun z hz ↦ by
    have hMzz : realWirtingerZZBar M z = 0 := by
      have hev : realWirtingerZ M =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
        Filter.eventuallyEq_of_mem (hΩo.mem_nhds hz) hMz
      rw [← wirtingerBarZ_realWirtingerZ, wirtingerBarZ_congr_of_eventuallyEq hev,
        wirtingerBarZ_const]
    have hzz := hw.zzbar_eq hz
    rw [hMzz] at hzz
    exact (mul_eq_zero.mp hzz.symm).resolve_left (ofReal_ne_zero.mpr (hre0 z hz))
  have hN_holo : DifferentiableOn ℂ (realWirtingerZ N) Ω :=
    (differentiableOn_realWirtingerZ_iff_zzbar_eq_zero hΩo hw.contDiffOn_N).mpr hN_harm
  obtain ⟨X₀, hX₀, hconf₀, hmt₀, hXz₀, ⟨c1, -, hc1, -⟩, -, hmet₀, hτH₀⟩ :=
    exists_marginallyTrapped_secondKind hΩo hΩs hw
  rcases hc with ⟨c, hc⟩
  let b : Fin 4 → ℝ := ![-(c + c1), 0, 0, 0]
  obtain ⟨hX, hconf, hmt, hXz_tr, hinv⟩ := translate_patch_invariants hΩo hX₀ hconf₀ hmt₀ b
  refine ⟨⟨c, hc⟩, hN_holo, hN_harm, fun z ↦ X₀ z + b, hX, hconf, hmt, fun z hz ↦ ?_,
    fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · dsimp only [b]
    rw [Pi.add_apply, hc1 z hz, hc z hz]
    simp only [Matrix.cons_val_zero]
    ring
  · rw [hXz_tr z hz, hXz₀ z hz, hMz z hz, zero_smul, zero_add]
  · rw [(hinv z).2.1, (hinv z).2.2, (hτH₀ z hz).1, (hτH₀ z hz).2, hN_harm z hz]
    simp
  · rw [(hinv z).1, (hmet₀ z hz).1, hMz z hz, zero_sub, Complex.normSq_neg, map_mul,
      Complex.normSq_ofReal]
    ring

end SecondWeierstrass

end Papers.arxiv_2202_09800

