module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udaya Ghai, Zhou Lu, Elad Hazan,
   "Non-convex online learning via algorithmic equivalence", arXiv:2205.15235 (v1),
   https://arxiv.org/abs/2205.15235. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Exponentiated Gradient via Quadratic Reparameterization (`arXiv:2205.15235v1`)

This module formalizes the Exponentiated Gradient (EG) example over the filled-in simplex from
Section 3.1 (`algorithm.tex`, lines 62–70, including Footnote 1) of Ghai–Lu–Hazan
(`arXiv:2205.15235v1`), stated on the canonical negative Shannon entropy `Convex.negEntropy` and
probability simplex `Convex.probSimplex` from `PaperLib.Analysis.Convex.SemiconvexSmooth`:

1. **Domains and quadratic reparameterization (`algorithm.tex:64-68`)**:
   `filledSimplex d` (`B_1^+`), `twoPositiveL2Ball d` (`2 B_2^+`), `quadReparam`
   (`q(u) = (1 / 4) u ⊙ u`), `quadReparamInv` (`q⁻¹(x)_i = 2 √(x_i)`), and the bijection
   `quadReparam '' twoPositiveL2Ball d = filledSimplex d`
   (`bijOn_quadReparam_twoPositiveL2Ball`, `quadReparam_image_twoPositiveL2Ball`).
2. **Hessian–Jacobian compatibility (`algorithm.tex:67`)**:
   `negEntropy_hessian_comp_quadReparam_jac` proves
   `∇² R(q(u)) (J_q(u) J_q(u)ᵀ) = I` for `R = Convex.negEntropy` and `q = quadReparam` on the
   strictly positive orthant.
3. **Genuine non-convexity and Footnote 1 (`algorithm.tex:62,64`)**:
   `exists_convex_loss_not_convexOn_comp_quadReparam` exhibits a convex linear loss `f` on
   `filledSimplex d` whose reparameterized composition `f ∘ quadReparam` is non-convex on
   `twoPositiveL2Ball d`; `not_convex_quadReparamInv_image_probSimplex` proves Footnote 1 that the
   preimage `quadReparamInv '' Convex.probSimplex (Fin d)` of the true probability simplex is not
   convex for `d ≥ 2`.
4. **Boundary singularities motivating smoothing (`algorithm.tex:70`)**:
   `negEntropy_d3_unbounded_on_filledSimplex` proves `‖D³(Convex.negEntropy)(x)‖` is unbounded on
   `filledSimplex d`, and `not_lipschitzOn_quadReparamInv_filledSimplex` proves `quadReparamInv`
   fails to be globally Lipschitz on `filledSimplex d`.

## Main declarations

- `Papers.arxiv_2205_15235.filledSimplex`, `Papers.arxiv_2205_15235.twoPositiveL2Ball`
- `Papers.arxiv_2205_15235.quadReparam`, `Papers.arxiv_2205_15235.quadReparamInv`
- `Papers.arxiv_2205_15235.bijOn_quadReparam_twoPositiveL2Ball`,
  `Papers.arxiv_2205_15235.quadReparam_image_twoPositiveL2Ball`
- `Papers.arxiv_2205_15235.negEntropy_hessian_comp_quadReparam_jac`
- `Papers.arxiv_2205_15235.exists_convex_loss_not_convexOn_comp_quadReparam`,
  `Papers.arxiv_2205_15235.not_convex_quadReparamInv_image_probSimplex`
- `Papers.arxiv_2205_15235.negEntropy_d3_unbounded_on_filledSimplex`,
  `Papers.arxiv_2205_15235.not_lipschitzOn_quadReparamInv_filledSimplex`

## Source correspondence

- `algorithm.tex` (Section 3.1, lines 62–70 & Footnote 1): `filledSimplex`, `twoPositiveL2Ball`,
  `quadReparam`, `quadReparamInv`, `bijOn_quadReparam_twoPositiveL2Ball`,
  `quadReparam_image_twoPositiveL2Ball`, `negEntropy_hessian_comp_quadReparam_jac`,
  `exists_convex_loss_not_convexOn_comp_quadReparam`,
  `not_convex_quadReparamInv_image_probSimplex`, `negEntropy_d3_unbounded_on_filledSimplex`,
  `not_lipschitzOn_quadReparamInv_filledSimplex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_15235

open Filter Set
open scoped BigOperators InnerProductSpace Topology

section CoordinateHelpers

variable {d : ℕ}

private noncomputable def coordProj (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap

@[simp] private lemma coordProj_apply (i : Fin d) (u : EuclideanSpace ℝ (Fin d)) :
    coordProj d i u = u i := rfl

private abbrev coordMap (d : ℕ) (φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ φ (u i))

private abbrev coordSum (d : ℕ) (ρ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, ρ (x i)

private noncomputable def singleCLM (d : ℕ) (i : Fin d) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ))

private lemma singleCLM_apply (i : Fin d) (c : ℝ) (j : Fin d) :
    singleCLM d i c j = if j = i then c else 0 := by simp [singleCLM, PiLp.single_apply]

private lemma coordMap_eq_sum (φ : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    coordMap d φ u = ∑ i : Fin d, singleCLM d i (φ (coordProj d i u)) := by
  ext j; simp [singleCLM_apply]

private lemma hasFDerivAt_comp_coordProj {φ : ℝ → ℝ} {c : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (i : Fin d) (h : HasDerivAt φ c (u i)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ φ (coordProj d i z))
      (c • coordProj d i) u := by
  have hsmul : (ContinuousLinearMap.toSpanSingleton ℝ c).comp (coordProj d i) =
      c • coordProj d i := by ext v; simp [mul_comm]
  simpa only [Function.comp_def, hsmul] using h.hasFDerivAt.comp u (coordProj d i).hasFDerivAt

private lemma norm_toLp_le_sqrt_mul {g : Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ i, |g i| ≤ M) : ‖WithLp.toLp 2 g‖ ≤ Real.sqrt d * M := by
  have hsq : ‖WithLp.toLp 2 g‖ ^ 2 ≤ (Real.sqrt d * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖WithLp.toLp 2 g i‖ ^ 2 ≤ ∑ _ : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg i) 2
      _ = (d : ℝ) * M ^ 2 := by simp
  nlinarith [norm_nonneg (WithLp.toLp 2 g), mul_nonneg (Real.sqrt_nonneg d) hM]

private lemma isOpen_coordBox {I : Set ℝ} (hI : IsOpen I) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I} := by
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I} = ⋂ i, (coordProj d i) ⁻¹' I by
    ext x; simp]
  exact isOpen_iInter_of_finite fun i ↦ hI.preimage (coordProj d i).continuous

private lemma isClosed_coordBox {I : Set ℝ} (hI : IsClosed I) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I} := by
  rw [show {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ I} = ⋂ i, (coordProj d i) ⁻¹' I by
    ext x; simp]
  exact isClosed_iInter fun i ↦ hI.preimage (coordProj d i).continuous

private lemma hasFDerivAt_coordMap {φ φ' : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, HasDerivAt φ (φ' (u i)) (u i)) :
    HasFDerivAt (coordMap d φ)
      (∑ i : Fin d, (singleCLM d i).comp (φ' (u i) • coordProj d i)) u := by
  rw [funext (coordMap_eq_sum φ)]
  exact HasFDerivAt.fun_sum fun i _ ↦
    (singleCLM d i).hasFDerivAt.comp u (hasFDerivAt_comp_coordProj i (hφ i))

private lemma fderiv_coordMap_apply {φ φ' : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, HasDerivAt φ (φ' (u i)) (u i)) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (coordMap d φ) u v = WithLp.toLp 2 (fun i ↦ φ' (u i) * v i) := by
  rw [(hasFDerivAt_coordMap hφ).fderiv]; ext j; simp [singleCLM_apply]

private lemma adjoint_fderiv_coordMap_apply {φ φ' : ℝ → ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ i, HasDerivAt φ (φ' (u i)) (u i)) (v : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (coordMap d φ) u).adjoint v = WithLp.toLp 2 (fun i ↦ φ' (u i) * v i) := by
  apply ext_inner_right ℝ; intro w
  rw [ContinuousLinearMap.adjoint_inner_left, fderiv_coordMap_apply hφ]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma toDual_toLp_eq_sum (w : Fin d → ℝ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 w) =
      ∑ i : Fin d, w i • coordProj d i := by
  ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]

private lemma hasGradientAt_coordSum {ρ ρ' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ∀ i, HasDerivAt ρ (ρ' (x i)) (x i)) :
    HasGradientAt (coordSum d ρ) (WithLp.toLp 2 (fun i ↦ ρ' (x i))) x := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_toLp_eq_sum]
  exact HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_comp_coordProj i (hρ i)

private lemma fderiv_coordSum_apply {ρ ρ' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ∀ i, HasDerivAt ρ (ρ' (x i)) (x i)) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (coordSum d ρ) x v = ∑ i : Fin d, ρ' (x i) * v i := by
  rw [(hasGradientAt_coordSum hρ).hasFDerivAt.fderiv]
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_comm]

private lemma hessianOperator_coordSum_apply {ρ ρ' ρ'' : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hρ : ∀ t ∈ I, HasDerivAt ρ (ρ' t) t) (hρ' : ∀ t ∈ I, HasDerivAt ρ' (ρ'' t) t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ I) (v : EuclideanSpace ℝ (Fin d)) :
    TauCeti.hessianOperator (coordSum d ρ) x v = WithLp.toLp 2 (fun i ↦ ρ'' (x i) * v i) := by
  have hev : gradient (coordSum d ρ) =ᶠ[𝓝 x] coordMap d ρ' := by
    filter_upwards [(isOpen_coordBox hI).mem_nhds hx] with z hz
    exact (hasGradientAt_coordSum (fun i ↦ hρ (z i) (hz i))).gradient
  rw [← TauCeti.fderiv_gradient, hev.fderiv_eq]
  exact fderiv_coordMap_apply (fun i ↦ hρ' (x i) (hx i)) v

private lemma fderiv3_coordSum_apply (ρ ρ' ρ'' ρ''' : ℝ → ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hρ : ∀ t ∈ I, HasDerivAt ρ (ρ' t) t) (hρ' : ∀ t ∈ I, HasDerivAt ρ' (ρ'' t) t)
    (hρ'' : ∀ t ∈ I, HasDerivAt ρ'' (ρ''' t) t) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ I)
    (u v w : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (coordSum d ρ))) x u v w =
      ∑ i : Fin d, ρ''' (x i) * u i * v i * w i := by
  let L₁ : Fin d → ℝ →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun i ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (coordProj d i)
  let L₂ : Fin d → ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun i ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((L₁ i).comp (coordProj d i))
  have hU : IsOpen {z : EuclideanSpace ℝ (Fin d) | ∀ i, z i ∈ I} := isOpen_coordBox hI
  have hev2 : fderiv ℝ (fderiv ℝ (coordSum d ρ)) =ᶠ[𝓝 x]
      fun z ↦ ∑ i, L₂ i (ρ'' (coordProj d i z)) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    have hev1 : fderiv ℝ (coordSum d ρ) =ᶠ[𝓝 z] fun y ↦ ∑ i, L₁ i (ρ' (coordProj d i y)) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      ext p; rw [fderiv_coordSum_apply (fun i ↦ hρ (y i) (hy i))]; simp [L₁]
    have hdf : HasFDerivAt (fun y ↦ ∑ i, L₁ i (ρ' (coordProj d i y)))
        (∑ i, (L₁ i).comp (ρ'' (z i) • coordProj d i)) z :=
      HasFDerivAt.fun_sum fun i _ ↦
        (L₁ i).hasFDerivAt.comp z (hasFDerivAt_comp_coordProj i (hρ' (z i) (hz i)))
    rw [hev1.fderiv_eq, hdf.fderiv]; ext p q; simp [L₁, L₂]
  have hdf3 : HasFDerivAt (fun z ↦ ∑ i, L₂ i (ρ'' (coordProj d i z)))
      (∑ i, (L₂ i).comp (ρ''' (x i) • coordProj d i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦
      (L₂ i).hasFDerivAt.comp x (hasFDerivAt_comp_coordProj i (hρ'' (x i) (hx i)))
  rw [hev2.fderiv_eq, hdf3.fderiv]
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    smul_apply, L₂, L₁, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, coordProj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hessianOperator_coordSum_comp_coordMap_jac (ρ ρ' ρ'' φ φ' : ℝ → ℝ)
    {I : Set ℝ} (hI : IsOpen I)
    (hρ : ∀ t ∈ I, HasDerivAt ρ (ρ' t) t) (hρ' : ∀ t ∈ I, HasDerivAt ρ' (ρ'' t) t)
    {u : EuclideanSpace ℝ (Fin d)} (hφu : ∀ i, φ (u i) ∈ I)
    (hφ : ∀ i, HasDerivAt φ (φ' (u i)) (u i)) {c : ℝ}
    (hdiag : ∀ i, ρ'' (φ (u i)) * (φ' (u i)) ^ 2 = c) :
    (TauCeti.hessianOperator (coordSum d ρ) (coordMap d φ u)).comp
        ((fderiv ℝ (coordMap d φ) u).comp (fderiv ℝ (coordMap d φ) u).adjoint) =
      c • ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  rw [adjoint_fderiv_coordMap_apply hφ, fderiv_coordMap_apply hφ,
    hessianOperator_coordSum_apply hI hρ hρ' hφu]
  ext i; simp only [PiLp.smul_apply, smul_eq_mul]
  rw [show ρ'' (φ (u i)) * (φ' (u i) * (φ' (u i) * v i)) =
    (ρ'' (φ (u i)) * (φ' (u i)) ^ 2) * v i by ring, hdiag i]

end CoordinateHelpers

section ExponentiatedGradient

variable {d : ℕ}

/-- Filled-in probability simplex `B_1^+ = {x ∈ ℝ^d | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}`. -/
@[expose] def filledSimplex (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i : Fin d, x i ≤ 1}

/-- Positive orthant of the Euclidean ball of radius `2`:
`2 B_2^+ = {u ∈ ℝ^d | (∀ i, 0 ≤ u i) ∧ ∑ i, (u i) ^ 2 ≤ 4}`. -/
@[expose] def twoPositiveL2Ball (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i : Fin d, (u i) ^ 2 ≤ 4}

/-- Elementwise quadratic reparameterization `q(u) = (1 / 4) u ⊙ u`. -/
@[expose] noncomputable def quadReparam (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (1 / 4 : ℝ) * (u i) ^ 2)

/-- Coordinatewise inverse `q⁻¹(x)_i = 2 √(x_i)` of `quadReparam` on the nonnegative orthant. -/
@[expose] noncomputable def quadReparamInv (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ 2 * Real.sqrt (x i))

@[simp] theorem quadReparam_apply (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    quadReparam u i = (1 / 4 : ℝ) * (u i) ^ 2 := rfl

@[simp] theorem quadReparamInv_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    quadReparamInv x i = 2 * Real.sqrt (x i) := rfl

/-- The origin belongs to `filledSimplex d`. -/
theorem zero_mem_filledSimplex (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ filledSimplex d :=
  ⟨fun _ ↦ le_rfl, by simp⟩

/-- `filledSimplex d` is nonempty for every `d`. -/
theorem nonempty_filledSimplex (d : ℕ) : (filledSimplex d).Nonempty := ⟨0, zero_mem_filledSimplex d⟩

/-- `filledSimplex d` is convex. -/
theorem convex_filledSimplex (d : ℕ) : Convex ℝ (filledSimplex d) := fun _ hx _ hy _ _ ha hb _ ↦
  ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]; nlinarith [hx.2, hy.2]⟩

/-- `filledSimplex d` is compact. -/
theorem isCompact_filledSimplex (d : ℕ) : IsCompact (filledSimplex d) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_
    (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt d, fun x hx ↦ by
      simpa using norm_toLp_le_sqrt_mul zero_le_one fun i ↦ by
        rw [abs_of_nonneg (hx.1 i)]
        exact (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2⟩)
  rw [show filledSimplex d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Ici (0 : ℝ)} ∩
      {x : EuclideanSpace ℝ (Fin d) | ∑ i : Fin d, x i ≤ 1} by ext x; rfl]
  exact (isClosed_coordBox isClosed_Ici).inter
    (isClosed_le (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i, x i)
      continuous_const)

/-- The origin belongs to `twoPositiveL2Ball d`. -/
theorem zero_mem_twoPositiveL2Ball (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ twoPositiveL2Ball d := ⟨fun _ ↦ le_rfl, by simp⟩

/-- `twoPositiveL2Ball d` is nonempty for every `d`. -/
theorem nonempty_twoPositiveL2Ball (d : ℕ) : (twoPositiveL2Ball d).Nonempty :=
  ⟨0, zero_mem_twoPositiveL2Ball d⟩

/-- `twoPositiveL2Ball d` is convex. -/
theorem convex_twoPositiveL2Ball (d : ℕ) : Convex ℝ (twoPositiveL2Ball d) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩
  have hnorm : ∀ w ∈ twoPositiveL2Ball d, ‖w‖ ≤ 2 := fun w hw ↦ by
    have : ‖w‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using hw.2
    nlinarith [norm_nonneg w]
  have hcomb : ‖a • u + b • v‖ ≤ 2 := (norm_add_le _ _).trans (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    nlinarith [hnorm u hu, hnorm v hv])
  have hsq : ‖a • u + b • v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (a • u + b • v)]
  rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [Real.norm_eq_abs, sq_abs] using hsq

/-- `quadReparam` maps `twoPositiveL2Ball d` bijectively onto `filledSimplex d`. -/
theorem bijOn_quadReparam_twoPositiveL2Ball (d : ℕ) :
    BijOn quadReparam (twoPositiveL2Ball d) (filledSimplex d) := by
  have hmaps : MapsTo quadReparam (twoPositiveL2Ball d) (filledSimplex d) := fun _ hu ↦
    ⟨fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _), by
      simp only [quadReparam_apply, ← Finset.mul_sum]; linarith [hu.2]⟩
  have hmapsInv : MapsTo quadReparamInv (filledSimplex d) (twoPositiveL2Ball d) := fun x hx ↦
    ⟨fun _ ↦ mul_nonneg two_pos.le (Real.sqrt_nonneg _), by
      have hsq : ∀ i : Fin d, (2 * Real.sqrt (x i)) ^ 2 = 4 * x i := fun i ↦ by
        rw [mul_pow, Real.sq_sqrt (hx.1 i)]; ring
      simp only [quadReparamInv_apply, hsq, ← Finset.mul_sum]; linarith [hx.2]⟩
  have hleft : LeftInvOn quadReparamInv quadReparam (twoPositiveL2Ball d) := fun u hu ↦ by
    ext i; simp only [quadReparamInv_apply, quadReparam_apply]
    rw [show (1 / 4 : ℝ) * (u i) ^ 2 = (u i / 2) ^ 2 by ring, Real.sqrt_sq (by linarith [hu.1 i])]
    ring
  have hright : RightInvOn quadReparamInv quadReparam (filledSimplex d) := fun x hx ↦ by
    ext i; simp only [quadReparam_apply, quadReparamInv_apply]
    rw [mul_pow, Real.sq_sqrt (hx.1 i)]; ring
  exact ⟨hmaps, hleft.injOn, hright.surjOn hmapsInv⟩

/-- Image identity `quadReparam '' twoPositiveL2Ball d = filledSimplex d`. -/
theorem quadReparam_image_twoPositiveL2Ball (d : ℕ) :
    quadReparam '' twoPositiveL2Ball d = filledSimplex d :=
  (bijOn_quadReparam_twoPositiveL2Ball d).image_eq

private lemma hasDerivAt_quadCoord {t : ℝ} :
    HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 2) ((1 / 2 : ℝ) * t) t := by
  convert (hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ) using 1; ring

private lemma hasDerivAt_negEntCoord {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ ↦ y * Real.log y) (Real.log s + 1) s := Real.hasDerivAt_mul_log hs.ne'

private lemma hasDerivAt_negEntCoord_d1 {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ ↦ Real.log y + 1) (s⁻¹) s := by
  simpa using (Real.hasDerivAt_log hs.ne').add_const (1 : ℝ)

private lemma hasDerivAt_negEntCoord_d2 {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(s ^ (-2 : ℝ))) s := by
  convert hasDerivAt_inv hs.ne' using 1; rw [Real.rpow_neg hs.le, Real.rpow_two]

/-- Hessian–Jacobian identity for negative Shannon entropy under quadratic reparameterization:
on `{u | ∀ i, 0 < u i}`, `∇²(Convex.negEntropy)(quadReparam u) (J_q(u) J_q(u)ᵀ) = I`. -/
theorem negEntropy_hessian_comp_quadReparam_jac {u : EuclideanSpace ℝ (Fin d)}
    (hu : ∀ i, 0 < u i) :
    (TauCeti.hessianOperator Convex.negEntropy (quadReparam u)).comp
      ((fderiv ℝ quadReparam u).comp (fderiv ℝ quadReparam u).adjoint) =
      ContinuousLinearMap.id ℝ _ := by
  rw [show (Convex.negEntropy : EuclideanSpace ℝ (Fin d) → ℝ) =
        coordSum d (fun y ↦ y * Real.log y) from funext Convex.negEntropy_def,
    show quadReparam = coordMap d (fun s ↦ (1 / 4 : ℝ) * s ^ 2) from rfl]
  simpa only [one_smul] using hessianOperator_coordSum_comp_coordMap_jac
    (fun y ↦ y * Real.log y) (fun y ↦ Real.log y + 1) (fun y ↦ y⁻¹)
    (fun s ↦ (1 / 4 : ℝ) * s ^ 2) (fun s ↦ (1 / 2 : ℝ) * s) isOpen_Ioi
    (fun _ ht ↦ hasDerivAt_negEntCoord ht) (fun _ ht ↦ hasDerivAt_negEntCoord_d1 ht)
    (fun i ↦ mul_pos (by positivity) (sq_pos_of_pos (hu i)))
    (fun _ ↦ hasDerivAt_quadCoord) (c := 1) fun i ↦ by field_simp [(hu i).ne']; ring

/-- For `d ≥ 1`, there exists a convex loss `f` on `filledSimplex d` whose quadratic
reparameterization `u ↦ f (quadReparam u)` is not convex on `twoPositiveL2Ball d`. -/
theorem exists_convex_loss_not_convexOn_comp_quadReparam (hd : 0 < d) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ConvexOn ℝ (filledSimplex d) f ∧
        ¬ ConvexOn ℝ (twoPositiveL2Ball d) (fun u ↦ f (quadReparam u)) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -coordProj d i₀ x
  refine ⟨f, ?_, ?_⟩
  · exact (-(coordProj d i₀).toLinearMap).convexOn (convex_filledSimplex d)
  · intro hconv
    let u : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)
    have hu : u ∈ twoPositiveL2Ball d := ⟨fun i ↦ by
      simp only [u, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]; split_ifs <;> norm_num, by
      simp only [u, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      have hsq : ∑ i : Fin d, (2 * if i = i₀ then (1 : ℝ) else 0) ^ 2 = 4 := by
        simp; norm_num
      linarith⟩
    have hmid := hconv.2 (zero_mem_twoPositiveL2Ball d) hu
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [f, coordProj_apply, quadReparam_apply, u, PiLp.smul_apply,
      PiLp.single_apply, ↓reduceIte, smul_eq_mul, smul_zero, zero_add] at hmid
    norm_num at hmid

/-- For `d ≥ 2`, the preimage `quadReparamInv '' Convex.probSimplex (Fin d)` of the probability
simplex (the positive orthant of the sphere of radius `2`) is not convex. -/
theorem not_convex_quadReparamInv_image_probSimplex (hd : 2 ≤ d) :
    ¬ Convex ℝ (quadReparamInv '' Convex.probSimplex (Fin d)) := by
  intro hconv
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    exact Nat.zero_ne_one hv
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ (1 : ℝ)
  have he₀_mem : e₀ ∈ Convex.probSimplex (Fin d) := by
    rw [Convex.mem_probSimplex_iff]
    exact ⟨fun i ↦ by simp only [e₀, PiLp.single_apply]; split_ifs <;> norm_num,
      by simp [e₀, PiLp.single_apply]⟩
  have he₁_mem : e₁ ∈ Convex.probSimplex (Fin d) := by
    rw [Convex.mem_probSimplex_iff]
    exact ⟨fun i ↦ by simp only [e₁, PiLp.single_apply]; split_ifs <;> norm_num,
      by simp [e₁, PiLp.single_apply]⟩
  have hmid := hconv ⟨e₀, he₀_mem, rfl⟩ ⟨e₁, he₁_mem, rfl⟩
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rcases hmid with ⟨x, hx, hxeq⟩
  rw [Convex.mem_probSimplex_iff] at hx
  have hsum_sq : ∑ i : Fin d, (quadReparamInv x i) ^ 2 = 4 := by
    have hsq : ∀ i : Fin d, (quadReparamInv x i) ^ 2 = 4 * x i := fun i ↦ by
      rw [quadReparamInv_apply, mul_pow, Real.sq_sqrt (hx.1 i)]; ring
    simp only [hsq, ← Finset.mul_sum, hx.2, mul_one]
  have hsum_sq' :
      ∑ i : Fin d, (((1 / 2 : ℝ) • quadReparamInv e₀ + (1 / 2 : ℝ) • quadReparamInv e₁) i) ^ 2 =
        4 := by
    simpa only [← hxeq] using hsum_sq
  have hval : ∀ i : Fin d,
      (((1 / 2 : ℝ) • quadReparamInv e₀ + (1 / 2 : ℝ) • quadReparamInv e₁) i) ^ 2 =
        if i = i₀ then 1 else if i = i₁ then 1 else 0 := fun i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, quadReparamInv_apply, e₀, e₁,
      PiLp.single_apply]
    by_cases h0 : i = i₀
    · subst h0; simp [hne]
    · by_cases h1 : i = i₁
      · subst h1; simp [hne.symm]
      · simp [h0, h1]
  simp only [hval] at hsum_sq'
  have hpair : (∑ i : Fin d, (if i = i₀ then (1 : ℝ) else if i = i₁ then 1 else 0)) = 2 := by
    have hsplit : ∀ i : Fin d,
        (if i = i₀ then (1 : ℝ) else if i = i₁ then 1 else 0) =
          (if i = i₀ then 1 else 0) + (if i = i₁ then 1 else 0) := fun i ↦ by
      by_cases h0 : i = i₀
      · subst h0; simp [hne]
      · simp [h0]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  linarith

/-- For `d ≥ 1`, the third Fréchet derivative of `Convex.negEntropy` is unbounded on
`filledSimplex d` as coordinates approach `0⁺`. -/
theorem negEntropy_d3_unbounded_on_filledSimplex (hd : 0 < d) (M : ℝ) :
    ∃ x ∈ filledSimplex d, M < ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Convex.negEntropy)) x‖ := by
  let s : ℝ := min (1 / (d : ℝ)) (1 / (|M| + 2))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs_pos : 0 < s := lt_min (div_pos zero_lt_one hd_pos) (by positivity)
  let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ s)
  have hx_mem : x ∈ filledSimplex d := ⟨fun _ ↦ hs_pos.le, by
    simp only [x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hd_pos.le).trans_eq
      (mul_one_div_cancel hd_pos.ne')⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    have : ‖e₀‖ ^ 2 = 1 ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀, PiLp.single_apply]
    nlinarith [norm_nonneg e₀]
  have hd3_val :
      fderiv ℝ (fderiv ℝ (fderiv ℝ Convex.negEntropy)) x e₀ e₀ e₀ = -(s ^ (-2 : ℝ)) := by
    rw [show (Convex.negEntropy : EuclideanSpace ℝ (Fin d) → ℝ) =
          coordSum d (fun y ↦ y * Real.log y) from funext Convex.negEntropy_def,
      fderiv3_coordSum_apply (fun y ↦ y * Real.log y) (fun y ↦ Real.log y + 1)
      (fun y ↦ y⁻¹) (fun y ↦ -(y ^ (-2 : ℝ))) isOpen_Ioi
      (fun _ ht ↦ hasDerivAt_negEntCoord ht) (fun _ ht ↦ hasDerivAt_negEntCoord_d1 ht)
      (fun _ ht ↦ hasDerivAt_negEntCoord_d2 ht) (fun _ ↦ by dsimp [x]; exact hs_pos)]
    simp [x, e₀, PiLp.single_apply]
  have hnorm_ge : s ^ (-2 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ Convex.negEntropy)) x‖ := by
    have h1 := ((fderiv ℝ (fderiv ℝ (fderiv ℝ Convex.negEntropy)) x) e₀ e₀).le_opNorm e₀
    have h2 := ((fderiv ℝ (fderiv ℝ (fderiv ℝ Convex.negEntropy)) x) e₀).le_opNorm e₀
    have h3 := (fderiv ℝ (fderiv ℝ (fderiv ℝ Convex.negEntropy)) x).le_opNorm e₀
    rw [he₀, mul_one] at h1 h2 h3
    rw [hd3_val, Real.norm_eq_abs, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hs_pos (-2))] at h1
    linarith
  have hinv : |M| + 2 ≤ s⁻¹ :=
    (le_inv_comm₀ (by positivity) hs_pos).mpr ((min_le_right _ _).trans_eq (one_div _))
  have hs_inv_sq : |M| + 2 ≤ s ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hs_pos.le, Real.rpow_two, ← inv_pow]; nlinarith [abs_nonneg M]
  exact ⟨x, hx_mem, by linarith [le_abs_self M]⟩

/-- For `d ≥ 1`, `quadReparamInv` is not globally Lipschitz on `filledSimplex d`. -/
theorem not_lipschitzOn_quadReparamInv_filledSimplex (hd : 0 < d) :
    ¬ ∃ G : ℝ, ∀ x ∈ filledSimplex d, ∀ y ∈ filledSimplex d,
      ‖quadReparamInv x - quadReparamInv y‖ ≤ G * ‖x - y‖ := by
  rintro ⟨G, hG⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    have : ‖e₀‖ ^ 2 = 1 ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀, PiLp.single_apply]
    nlinarith [norm_nonneg e₀]
  let c : ℝ := max G 0 + 3
  let s : ℝ := 1 / c ^ 2
  have hc_ge3 : 3 ≤ c := by linarith [le_max_right G 0]
  have hs_pos : 0 < s := by positivity
  let x : EuclideanSpace ℝ (Fin d) := s • e₀
  have hx_mem : x ∈ filledSimplex d := ⟨fun i ↦ by
    simp only [x, e₀, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]; split_ifs <;> positivity, by
    simp only [x, e₀, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [div_le_one (by positivity)]; nlinarith⟩
  have hnorm_qInv : ‖quadReparamInv x‖ = 2 * Real.sqrt s := by
    have : ‖quadReparamInv x‖ ^ 2 = (2 * Real.sqrt s) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [quadReparamInv_apply, x, e₀, PiLp.single_apply, apply_ite Real.sqrt]
    nlinarith [norm_nonneg (quadReparamInv x), Real.sqrt_nonneg s]
  have hbound := hG x hx_mem 0 (zero_mem_filledSimplex d)
  rw [show quadReparamInv (0 : EuclideanSpace ℝ (Fin d)) = 0 by ext i; simp, sub_zero, sub_zero,
    hnorm_qInv, norm_smul, Real.norm_of_nonneg hs_pos.le, he₀, mul_one, Real.sqrt_div zero_le_one,
    Real.sqrt_one, Real.sqrt_sq (by linarith)] at hbound
  have hmul : G * s ≤ 1 / c :=
    (mul_le_mul_of_nonneg_right (show G ≤ c by dsimp [c]; linarith [le_max_left G 0])
      hs_pos.le).trans_eq (by dsimp [s]; field_simp [(by linarith : c ≠ 0)])
  linarith [show (0 : ℝ) < 1 / c by positivity]

end ExponentiatedGradient

end Papers.arxiv_2205_15235
