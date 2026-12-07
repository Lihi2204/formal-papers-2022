module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael I. Tribelsky, Boris Y. Rubinstein,
   "Nature of the Poynting Vector Field Singularities in Resonant Light Scattering by
   Nanoparticles", arXiv:2205.03482 (v2), https://arxiv.org/abs/2205.03482, DOI:
   https://doi.org/10.3390/nano12111878. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2205_03482.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Three-Dimensional Poynting Streamlines, Maxwell Divergence, and Integrated Trajectories

This module formalizes the three-dimensional streamline differential equations, dimensionless scale
transformations, monochromatic Poynting-vector divergence identity, field-induced versus
polarization-induced zero dichotomy, invariant-plane Jacobian decoupling, cubic characteristic
polynomial factorization, and exact integrated 3D streamline trajectories for `arXiv:2205.03482v2`
(M. I. Tribelsky and B. Y. Rubinstein, *Nanomaterials* 2022, 12(11), 1878).

## Main declarations

* `isStreamline3D_rescale_image_iff`, `isStreamline3D_rescale_iff`: equivalence between dimensional
  and dimensionless rescaled Poynting streamlines.
* `div3D_poyntingField_eq`, `div3D_poyntingField_eq_zero_of_lossless`: exact Poynting divergence
  identity and vanishing divergence in lossless media.
* `field_induced_or_polarization_induced_iff`, `not_isFieldInduced_and_isPolarizationInduced`:
  partition of Poynting zeros into field-induced and polarization-induced singularities.
* `jacobian3D_invariantPlane_entries`, `hasFDerivAt_invariantPlane_3D`, `gamma3D_eq_neg_half_syy`,
  `alpha3DComplex_sq`, `charpoly_eval_jacobian3D_iff`: invariant-plane decoupling, Fréchet
  linearization, and cubic root factorization.
* `streamline3DInPlaneX_eq_real_of_discriminant_pos`, `streamline3D_inPlane_isStreamline`,
  `streamline3D_invariantPlane_isStreamline`: exact closed-form linearized 3D trajectories.

## Source correspondence

- `nanomaterials.tex`:
  - Sec. 3.1,  (lines 197–206): `isStreamline3D_rescale_image_iff`,
    `isStreamline3D_rescale_iff`.
  - Sec. 3.1 (lines 193, 259–265) & Sec. 3.2 (lines 303, 325): `div3D_poyntingField_eq`,
    `div3D_poyntingField_eq_zero_of_lossless`, `isFieldInduced_iff_e_or_h`,
    `field_induced_or_polarization_induced_iff`, `not_isFieldInduced_and_isPolarizationInduced`.
  - Sec. 3.1, –, , ,
     (lines 208–247): `jacobian3D_invariantPlane_entries`,
    `hasFDerivAt_invariantPlane_3D`, `gamma3D_eq_neg_half_syy`,
    `gamma3D_jacobian3D_of_div3D_eq_zero`, `alpha3DComplex_eq_real`,
    `alpha3DComplex_eq_I_mul`, `alpha3DComplex_sq`, `alpha3DComplex_ne_zero_iff`,
    `charpoly_eval_jacobian3D_iff`, `streamline3DInPlaneX_eq_real_of_discriminant_pos`,
    `streamline3DInPlaneZ_eq_real_of_discriminant_pos`,
    `streamline3DInPlaneX_eq_trig_of_discriminant_neg`,
    `streamline3DInPlaneZ_eq_trig_of_discriminant_neg`, `streamline3D_inPlane_isStreamline`,
    `streamline3D_invariantPlane_isStreamline`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_03482

open Complex Filter Matrix MeasureTheory Metric Polynomial Set
open scoped Topology

/-! ### 1. Dimensionless Rescaling of 3D Streamlines -/

private lemma hasDerivAt_linear_scale (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s) a t := by
  have h := (hasDerivAt_id' t).const_mul a
  rwa [mul_one] at h

/-- On any effective-time domain `I`, a trajectory `r` satisfies the dimensional streamline
equation $(S_0 / c)\, d\mathbf{r}/dt = \mathbf{S}(\mathbf{r})$ on `I` if and only if the
dimensionless rescaled trajectory $t_{\mathrm{new}} \mapsto \mathbf{r}(R t_{\mathrm{new}} / c) / R$
satisfies $d\mathbf{r}_{\mathrm{new}}/dt_{\mathrm{new}} =
\mathbf{S}_{\mathrm{new}}(\mathbf{r}_{\mathrm{new}})$ on the rescaled time image
$\{t c / R : t \in I\}$. -/
theorem isStreamline3D_rescale_image_iff {S₀ c R : ℝ} (hS₀ : 0 < S₀) (hc : 0 < c) (hR : 0 < R)
    (S : Euclid3 → Euclid3) (r : ℝ → Euclid3) (I : Set ℝ) :
    IsStreamlineDim S₀ c S r I ↔
      IsStreamline3D (rescaleField R S₀ S)
        (fun tNew ↦ rescalePos R (r (R * tNew / c))) (rescaleTime c R '' I) := by
  have hS₀' : S₀ ≠ 0 := hS₀.ne'
  have hc' : c ≠ 0 := hc.ne'
  have hR' : R ≠ 0 := hR.ne'
  simp only [isStreamlineDim_iff, isStreamline3D_iff, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h t ht
    obtain ⟨v, hv, hSv⟩ := h t ht
    have ht_inv : R * rescaleTime c R t / c = t := by rw [rescaleTime_apply]; field_simp
    have hg : HasDerivAt (fun s : ℝ ↦ R * s / c) (R / c) (rescaleTime c R t) :=
      (hasDerivAt_linear_scale (R / c) (rescaleTime c R t)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by ring)
    have hv' : HasDerivAt r v (R * rescaleTime c R t / c) := ht_inv.symm ▸ hv
    have hcomp : HasDerivAt (fun tNew ↦ rescalePos R (r (R * tNew / c)))
        ((1 / R) • ((R / c) • v)) (rescaleTime c R t) :=
      ((hv'.scomp (rescaleTime c R t) hg).const_smul (1 / R)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by simp)
    have hv_eq : (1 / R) • ((R / c) • v) =
        rescaleField R S₀ S (rescalePos R (r (R * rescaleTime c R t / c))) := by
      rw [ht_inv, rescaleField_apply, rescalePos_apply, smul_smul, smul_smul]
      have hRR : R * (1 / R) = 1 := by field_simp
      rw [hRR, one_smul, ← hSv, smul_smul]; congr 1; field_simp
    exact hv_eq ▸ hcomp
  · intro h t ht
    have hNew := h t ht
    let rNew : ℝ → Euclid3 := fun tNew ↦ rescalePos R (r (R * tNew / c))
    have hr_eq : ∀ τ : ℝ, r τ = R • rNew (rescaleTime c R τ) := fun τ ↦ by
      ext i
      simp only [rNew, rescalePos_apply, rescaleTime_apply, PiLp.smul_apply, smul_eq_mul]
      have hτ : R * (τ * c / R) / c = τ := by field_simp
      rw [hτ]; field_simp
    have hg : HasDerivAt (rescaleTime c R) (c / R) t :=
      (hasDerivAt_linear_scale (c / R) t).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by rw [rescaleTime_apply]; ring)
    have hderiv : HasDerivAt r
        (R • ((c / R) • rescaleField R S₀ S (rNew (rescaleTime c R t)))) t :=
      ((hNew.scomp t hg).const_smul R).congr_of_eventuallyEq (Eventually.of_forall hr_eq)
    refine ⟨R • ((c / R) • rescaleField R S₀ S (rNew (rescaleTime c R t))), hderiv, ?_⟩
    simp only [rNew, rescaleField_apply, rescalePos_apply, rescaleTime_apply, smul_smul]
    have ht_inv : R * (t * c / R) / c = t := by field_simp
    have hRR : R * (1 / R) = 1 := by field_simp
    have hcoef : S₀ / c * (R * (c / R * (1 / S₀))) = 1 := by field_simp
    rw [ht_inv, hRR, one_smul, hcoef, one_smul]

/-- Global equivalence between the dimensional streamline equation
$(S_0 / c)\, d\mathbf{r}/dt = \mathbf{S}(\mathbf{r})$ on $\mathbb{R}$ and the dimensionless
autonomous streamline equation $d\mathbf{r}_{\mathrm{new}}/dt_{\mathrm{new}} =
\mathbf{S}_{\mathrm{new}}(\mathbf{r}_{\mathrm{new}})$ on $\mathbb{R}$ for positive scale constants
$S_0, c, R > 0$. -/
theorem isStreamline3D_rescale_iff {S₀ c R : ℝ} (hS₀ : 0 < S₀) (hc : 0 < c) (hR : 0 < R)
    (S : Euclid3 → Euclid3) (r : ℝ → Euclid3) :
    IsStreamlineDim S₀ c S r univ ↔
      IsStreamline3D (rescaleField R S₀ S)
        (fun tNew ↦ rescalePos R (r (R * tNew / c))) univ := by
  have himg : rescaleTime c R '' (univ : Set ℝ) = univ := by
    ext tNew; simp only [mem_image, mem_univ, true_and, iff_true, rescaleTime_apply]
    refine ⟨R * tNew / c, ?_⟩
    have hc' : c ≠ 0 := hc.ne'
    have hR' : R ≠ 0 := hR.ne'
    field_simp
  exact (isStreamline3D_rescale_image_iff hS₀ hc hR S r univ).trans (by rw [himg])

/-! ### 2. Poynting Vector Divergence Identity and Singularity Field Classes -/

private lemma partialDerivReal_cross_re_term {f g : Euclid3 → ℂ} {r : Euclid3}
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r) (j : Fin 3) :
    partialDerivReal j (fun p ↦ (f p * starRingEnd ℂ (g p)).re) r =
      (partialDerivComplex j f r * starRingEnd ℂ (g r) +
        f r * starRingEnd ℂ (partialDerivComplex j g r)).re := by
  have hcg : HasFDerivAt (fun p ↦ starRingEnd ℂ (g p))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g r)) r :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp r hg.hasFDerivAt
  have hmul : HasFDerivAt (fun p ↦ f p * starRingEnd ℂ (g p))
      (f r • (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g r)) +
        starRingEnd ℂ (g r) • fderiv ℝ f r) r :=
    hf.hasFDerivAt.mul hcg
  have hre := DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp r hmul).fderiv
    (EuclideanSpace.single j 1)
  rw [partialDerivReal_apply]
  refine Eq.trans hre ?_
  change (f r * starRingEnd ℂ (fderiv ℝ g r (EuclideanSpace.single j 1)) +
      starRingEnd ℂ (g r) * fderiv ℝ f r (EuclideanSpace.single j 1)).re = _
  rw [← partialDerivComplex_apply, ← partialDerivComplex_apply]
  congr 1; ring

/-- Pointwise Poynting-vector divergence identity for monochromatic Maxwell fields on an open
region $U \subseteq \mathbb{R}^3$:
$\mathrm{div}\,\mathbf{S}(\mathbf{r}) =
-k\bigl(\mathrm{Im}\,\mu\,\|\mathbf{H}(\mathbf{r})\|^2 +
\mathrm{Im}\,\varepsilon\,\|\mathbf{E}(\mathbf{r})\|^2\bigr)$. -/
theorem div3D_poyntingField_eq {k : ℝ} {ε μ : ℂ} {E H : Euclid3 → Vec3C} {U : Set Euclid3}
    (hU : IsOpen U) (hMax : IsMonochromaticMaxwell k ε μ E H U) {r : Euclid3} (hr : r ∈ U) :
    div3D (poyntingField E H) r = -k * (μ.im * ‖H r‖ ^ 2 + ε.im * ‖E r‖ ^ 2) := by
  rw [isMonochromaticMaxwell_iff] at hMax
  rcases hMax with ⟨hE_reg, hH_reg, hcurlE, hcurlH⟩
  have hEdiff : ∀ m : Fin 3, DifferentiableAt ℝ (fun p ↦ E p m) r := fun m ↦
    (((EuclideanSpace.proj m : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp r
      ((hE_reg.contDiffAt (hU.mem_nhds hr)).differentiableAt one_ne_zero))
  have hHdiff : ∀ m : Fin 3, DifferentiableAt ℝ (fun p ↦ H p m) r := fun m ↦
    (((EuclideanSpace.proj m : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.comp r
      ((hH_reg.contDiffAt (hU.mem_nhds hr)).differentiableAt one_ne_zero))
  have hsub_pd : ∀ (j : Fin 3) (m n : Fin 3),
      partialDerivReal j
        (fun p ↦ (E p m * starRingEnd ℂ (H p n) - E p n * starRingEnd ℂ (H p m)).re) r =
      (partialDerivComplex j (fun p ↦ E p m) r * starRingEnd ℂ (H r n) +
        E r m * starRingEnd ℂ (partialDerivComplex j (fun p ↦ H p n) r) -
        (partialDerivComplex j (fun p ↦ E p n) r * starRingEnd ℂ (H r m) +
          E r n * starRingEnd ℂ (partialDerivComplex j (fun p ↦ H p m) r))).re := by
    intro j m n
    have hd1 : DifferentiableAt ℝ (fun p ↦ (E p m * starRingEnd ℂ (H p n)).re) r :=
      Complex.reCLM.differentiableAt.comp r
        ((hEdiff m).mul (Complex.conjCLE.differentiableAt.comp r (hHdiff n)))
    have hd2 : DifferentiableAt ℝ (fun p ↦ (E p n * starRingEnd ℂ (H p m)).re) r :=
      Complex.reCLM.differentiableAt.comp r
        ((hEdiff n).mul (Complex.conjCLE.differentiableAt.comp r (hHdiff m)))
    have hfun : (fun p ↦ (E p m * starRingEnd ℂ (H p n) - E p n * starRingEnd ℂ (H p m)).re) =
        (fun p ↦ (E p m * starRingEnd ℂ (H p n)).re - (E p n * starRingEnd ℂ (H p m)).re) :=
      funext fun _ ↦ Complex.sub_re _ _
    rw [hfun, partialDerivReal_apply]
    change fderiv ℝ
        ((fun p ↦ (E p m * starRingEnd ℂ (H p n)).re) -
          (fun p ↦ (E p n * starRingEnd ℂ (H p m)).re)) r (EuclideanSpace.single j 1) = _
    rw [fderiv_sub hd1 hd2, FunLike.coe_sub, Pi.sub_apply, ← partialDerivReal_apply,
      ← partialDerivReal_apply, partialDerivReal_cross_re_term (hEdiff m) (hHdiff n) j,
      partialDerivReal_cross_re_term (hEdiff n) (hHdiff m) j, ← Complex.sub_re]
  rw [div3D_def]
  simp only [poyntingField_apply, poyntingVecAt_apply_zero, poyntingVecAt_apply_one,
    poyntingVecAt_apply_two]
  rw [hsub_pd 0 1 2, hsub_pd 1 2 0, hsub_pd 2 0 1, ← Complex.add_re, ← Complex.add_re]
  trans (((classicalCurlVec3C E r 0 * starRingEnd ℂ (H r 0) +
      classicalCurlVec3C E r 1 * starRingEnd ℂ (H r 1) +
      classicalCurlVec3C E r 2 * starRingEnd ℂ (H r 2)) -
    (E r 0 * starRingEnd ℂ (classicalCurlVec3C H r 0) +
      E r 1 * starRingEnd ℂ (classicalCurlVec3C H r 1) +
      E r 2 * starRingEnd ℂ (classicalCurlVec3C H r 2))).re)
  · congr 1
    simp only [classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one,
      classicalCurlVec3C_apply_two, map_sub]
    ring
  rw [hcurlE r hr, hcurlH r hr]
  simp only [PiLp.smul_apply, smul_eq_mul, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  rw [EuclideanSpace.norm_sq_eq (H r), EuclideanSpace.norm_sq_eq (E r),
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- In a non-dissipative medium ($\mathrm{Im}\,\varepsilon = 0$ and $\mathrm{Im}\,\mu = 0$), the
Poynting vector field of any monochromatic Maxwell solution has identically vanishing divergence on
$U$. -/
theorem div3D_poyntingField_eq_zero_of_lossless {k : ℝ} {ε μ : ℂ} {E H : Euclid3 → Vec3C}
    {U : Set Euclid3} (hU : IsOpen U) (hMax : IsMonochromaticMaxwell k ε μ E H U)
    (hε : ε.im = 0) (hμ : μ.im = 0) {r : Euclid3} (hr : r ∈ U) :
    div3D (poyntingField E H) r = 0 := by
  rw [div3D_poyntingField_eq hU hMax hr, hε, hμ]; ring

/-- A field-induced Poynting singularity is equivalently either E-field-induced or
H-field-induced. -/
theorem isFieldInduced_iff_e_or_h (E H : Euclid3 → Vec3C) (r₀ : Euclid3) :
    IsFieldInduced E H r₀ ↔ IsEFieldInduced E H r₀ ∨ IsHFieldInduced E H r₀ := by
  simp only [isFieldInduced_iff, isEFieldInduced_iff, isHFieldInduced_iff]; tauto

/-- Exhaustive dichotomy of Poynting zeros: $\mathbf{S}(\mathbf{r}_0) = 0$ holds if and only if
$\mathbf{r}_0$ is either a field-induced singularity or a polarization-induced singularity. -/
theorem field_induced_or_polarization_induced_iff (E H : Euclid3 → Vec3C) (r₀ : Euclid3) :
    poyntingField E H r₀ = 0 ↔ IsFieldInduced E H r₀ ∨ IsPolarizationInduced E H r₀ := by
  simp only [isFieldInduced_iff, isPolarizationInduced_iff]
  by_cases hE : E r₀ = 0 <;> by_cases hH : H r₀ = 0 <;> tauto

/-- Mutual exclusivity of field-induced and polarization-induced Poynting singularities. -/
theorem not_isFieldInduced_and_isPolarizationInduced (E H : Euclid3 → Vec3C) (r₀ : Euclid3) :
    ¬ (IsFieldInduced E H r₀ ∧ IsPolarizationInduced E H r₀) := by
  simp only [isFieldInduced_iff, isPolarizationInduced_iff]; tauto

/-! ### 3. 3D Invariant-Plane Linearization, Eigenvalues, and Exact Trajectories -/

/-- If the coordinate plane $y = 0$ is invariant under a differentiable 3D vector field `S`, then at
every point $\mathbf{r}_0$ on $y = 0$ the transversal row of the 3D Jacobian decouples from the
in-plane coordinates: $\partial_x S_y(\mathbf{r}_0) = 0$ and $\partial_z S_y(\mathbf{r}_0) = 0$. -/
theorem jacobian3D_invariantPlane_entries {S : Euclid3 → Euclid3} {r₀ : Euclid3}
    (hS : DifferentiableAt ℝ S r₀) (hInv : IsInvariantPlaneYZero S) (hr₀ : r₀ 1 = 0) :
    jacobian3D S r₀ 1 0 = 0 ∧ jacobian3D S r₀ 1 2 = 0 := by
  rw [isInvariantPlaneYZero_iff] at hInv
  simp only [jacobian3D_apply, partialDerivReal_apply]
  have hd : DifferentiableAt ℝ (fun p ↦ S p 1) r₀ :=
    (EuclideanSpace.proj (1 : Fin 3) : Euclid3 →L[ℝ] ℝ).differentiableAt.comp r₀ hS
  have hdir : ∀ (j : Fin 3),
      (∀ t : ℝ, S (r₀ + t • EuclideanSpace.single j 1) 1 = 0) →
      fderiv ℝ (fun p ↦ S p 1) r₀ (EuclideanSpace.single j 1) = 0 := by
    intro j hzero
    have hline : HasDerivAt (fun t : ℝ ↦ r₀ + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j 1) 0 := by
      have h0 := ((hasDerivAt_id' (0 : ℝ)).smul_const
        (EuclideanSpace.single j (1 : ℝ))).const_add r₀
      rw [one_smul] at h0
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hconst : HasDerivAt ((fun p ↦ S p 1) ∘ fun t : ℝ ↦ r₀ + t • EuclideanSpace.single j 1)
        0 0 := (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ hzero t)
    exact hcomp.unique hconst
  refine ⟨hdir 0 fun t ↦ ?_, hdir 2 fun t ↦ ?_⟩
  · have hp : r₀ + t • EuclideanSpace.single 0 1 = WithLp.toLp 2 ![r₀ 0 + t, 0, r₀ 2] := by
      ext i; fin_cases i <;> simp [hr₀]
    rw [hp, hInv]
  · have hp : r₀ + t • EuclideanSpace.single 2 1 = WithLp.toLp 2 ![r₀ 0, 0, r₀ 2 + t] := by
      ext i; fin_cases i <;> simp [hr₀]
    rw [hp, hInv]

/-- First-order Taylor linearization of a differentiable 3D vector field `S` around a point
$\mathbf{r}_0$ on the invariant plane $y = 0$: `S` has Fréchet derivative
$\mathbf{v} \mapsto J \mathbf{v}$ at $\mathbf{r}_0$ where
$J = \mathrm{jacobian3D}\,S\,\mathbf{r}_0$, whose transversal component simplifies to
$s_{yy} v_y$. -/
theorem hasFDerivAt_invariantPlane_3D {S : Euclid3 → Euclid3} {r₀ : Euclid3}
    (hS : DifferentiableAt ℝ S r₀) (hInv : IsInvariantPlaneYZero S) (hr₀ : r₀ 1 = 0) :
    HasFDerivAt S (fderiv ℝ S r₀) r₀ ∧
      (∀ v : Euclid3, fderiv ℝ S r₀ v = WithLp.toLp 2 ((jacobian3D S r₀).mulVec v.ofLp)) ∧
      (∀ v : Euclid3, (fderiv ℝ S r₀ v) 1 = jacobian3D S r₀ 1 1 * v 1) := by
  obtain ⟨h10, h12⟩ := jacobian3D_invariantPlane_entries hS hInv hr₀
  have hmul (v : Euclid3) :
      fderiv ℝ S r₀ v = WithLp.toLp 2 ((jacobian3D S r₀).mulVec v.ofLp) := by
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 +
        v 2 • EuclideanSpace.single 2 1 := by
      ext i; fin_cases i <;> simp
    ext n
    have hproj : fderiv ℝ (fun p ↦ S p n) r₀ =
        (EuclideanSpace.proj n : Euclid3 →L[ℝ] ℝ).comp (fderiv ℝ S r₀) :=
      ((EuclideanSpace.proj n : Euclid3 →L[ℝ] ℝ).hasFDerivAt.comp r₀ hS.hasFDerivAt).fderiv
    have hcoord : (fderiv ℝ S r₀ v) n = fderiv ℝ (fun p ↦ S p n) r₀ v :=
      (DFunLike.congr_fun hproj v).symm
    rw [hcoord]
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul, ← partialDerivReal_apply, ← jacobian3D_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  refine ⟨hS.hasFDerivAt, hmul, fun v ↦ ?_⟩
  rw [hmul v]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h10, h12]
  ring

/-- For any trace-free $3 \times 3$ real Jacobian $J$, the diagonal entries sum to zero and the
in-plane expansion/contraction index $\gamma = (J_{00} + J_{22}) / 2$ satisfies
$\gamma = -J_{11} / 2$ (equivalently $J_{11} = -2\gamma$). -/
theorem gamma3D_eq_neg_half_syy {J : Matrix (Fin 3) (Fin 3) ℝ} (htr : J.trace = 0) :
    J 0 0 + J 1 1 + J 2 2 = 0 ∧ gamma3D J = -J 1 1 / 2 ∧ J 1 1 = -2 * gamma3D J := by
  have hsum : J 0 0 + J 1 1 + J 2 2 = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using htr
  rw [gamma3D_apply]; exact ⟨hsum, by linarith, by linarith⟩

/-- At any point where $\mathrm{div}\,\mathbf{S}(\mathbf{r}_0) = 0$, the 3D Jacobian satisfies
$s_{xx} + s_{yy} + s_{zz} = 0$ and $\gamma = -s_{yy} / 2$. -/
theorem gamma3D_jacobian3D_of_div3D_eq_zero {S : Euclid3 → Euclid3} {r₀ : Euclid3}
    (hdiv : div3D S r₀ = 0) :
    jacobian3D S r₀ 0 0 + jacobian3D S r₀ 1 1 + jacobian3D S r₀ 2 2 = 0 ∧
      gamma3D (jacobian3D S r₀) = -jacobian3D S r₀ 1 1 / 2 ∧
      jacobian3D S r₀ 1 1 = -2 * gamma3D (jacobian3D S r₀) :=
  gamma3D_eq_neg_half_syy (by rw [trace_jacobian3D, hdiv])

/-- When the in-plane discriminant is nonnegative, the complex spectral half-splitting coincides
with its real counterpart `alpha3DReal`. -/
theorem alpha3DComplex_eq_real {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hΔ : 0 ≤ inPlaneDiscriminant3D J) :
    alpha3DComplex J = (alpha3DReal J : ℂ) := by
  rw [alpha3DComplex_def, alpha3DReal_apply]; simp only [hΔ, ↓reduceIte]

/-- When the in-plane discriminant is strictly negative, the complex spectral half-splitting is
purely imaginary and equal to $i \sqrt{-\Delta} / 2$. -/
theorem alpha3DComplex_eq_I_mul {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hΔ : inPlaneDiscriminant3D J < 0) :
    alpha3DComplex J = Complex.I * ((Real.sqrt (-inPlaneDiscriminant3D J) / 2 : ℝ) : ℂ) := by
  have hnot : ¬ 0 ≤ inPlaneDiscriminant3D J := not_le_of_gt hΔ
  rw [alpha3DComplex_def]; simp only [hnot, ↓reduceIte]

/-- Unconditional algebraic square identity $\alpha^2 = \Delta / 4$ in $\mathbb{C}$ for both
nonnegative and negative values of the in-plane discriminant
$\Delta = (s_{xx} - s_{zz})^2 + 4 s_{xz} s_{zx}$. -/
theorem alpha3DComplex_sq (J : Matrix (Fin 3) (Fin 3) ℝ) :
    (alpha3DComplex J) ^ 2 = ((inPlaneDiscriminant3D J : ℝ) : ℂ) / 4 := by
  rw [alpha3DComplex_def]
  by_cases hΔ : 0 ≤ inPlaneDiscriminant3D J
  · simp only [hΔ, ↓reduceIte, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt hΔ]; push_cast; ring
  · simp only [hΔ, ↓reduceIte]
    have hneg : 0 ≤ -inPlaneDiscriminant3D J := by linarith
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, div_pow, Real.sq_sqrt hneg]; push_cast; ring

/-- The complex spectral half-splitting $\alpha$ is nonzero if and only if the in-plane
discriminant is nonzero. -/
theorem alpha3DComplex_ne_zero_iff (J : Matrix (Fin 3) (Fin 3) ℝ) :
    alpha3DComplex J ≠ 0 ↔ inPlaneDiscriminant3D J ≠ 0 := by
  rw [ne_eq, ← sq_eq_zero_iff, alpha3DComplex_sq]
  refine ⟨fun h h0 ↦ h (by rw [h0]; norm_num), fun h h0 ↦ ?_⟩
  have hc : ((inPlaneDiscriminant3D J : ℝ) : ℂ) = 0 := by linear_combination 4 * h0
  exact h (Complex.ofReal_eq_zero.mp hc)

/-- Characteristic-root factorization of a trace-free $3 \times 3$ Jacobian with invariant plane
$y = 0$ ($J_{10} = J_{12} = 0$): the complex characteristic polynomial vanishes at $\kappa$ if and
only if $\kappa = -2\gamma$, $\kappa = \gamma + \alpha$, or $\kappa = \gamma - \alpha$. -/
theorem charpoly_eval_jacobian3D_iff {J : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : J 1 0 = 0) (h12 : J 1 2 = 0) (htr : J.trace = 0) (κ : ℂ) :
    (J.map Complex.ofReal).charpoly.eval κ = 0 ↔
      κ = -2 * (gamma3D J : ℂ) ∨
        κ = (gamma3D J : ℂ) + alpha3DComplex J ∨
        κ = (gamma3D J : ℂ) - alpha3DComplex J := by
  obtain ⟨_, _, hJ11⟩ := gamma3D_eq_neg_half_syy htr
  have hαsq := alpha3DComplex_sq J
  rw [Matrix.eval_charpoly]
  have hfac : (Matrix.scalar (Fin 3) κ - J.map Complex.ofReal).det =
      (κ - (-2 * (gamma3D J : ℂ))) *
        (κ - ((gamma3D J : ℂ) + alpha3DComplex J)) *
        (κ - ((gamma3D J : ℂ) - alpha3DComplex J)) := by
    simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Matrix.map_apply, Fin.isValue, ↓reduceIte, h10, h12, hJ11, gamma3D_apply]
    rw [inPlaneDiscriminant3D_apply] at hαsq; push_cast at hαsq ⊢
    linear_combination (κ + ((J 0 0 : ℂ) + (J 2 2 : ℂ))) * hαsq
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

private lemma complex_hyp_re_of_real (A a c t : ℝ) :
    (((A : ℂ) / (2 * (a : ℂ)) * Complex.sinh ((a : ℂ) * (t : ℂ)) +
      (c : ℂ) * Complex.cosh ((a : ℂ) * (t : ℂ)))).re =
      A / (2 * a) * Real.sinh (a * t) + c * Real.cosh (a * t) := by
  have harg : (a : ℂ) * (t : ℂ) = ((a * t : ℝ) : ℂ) := by push_cast; rfl
  rw [harg, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have hc : (A : ℂ) / (2 * (a : ℂ)) * (Real.sinh (a * t) : ℂ) +
      (c : ℂ) * (Real.cosh (a * t) : ℂ) =
      ((A / (2 * a) * Real.sinh (a * t) + c * Real.cosh (a * t) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.ofReal_re]

private lemma complex_hyp_re_of_imag (A ω c t : ℝ) (hω : ω ≠ 0) :
    (((A : ℂ) / (2 * (Complex.I * (ω : ℂ))) * Complex.sinh (Complex.I * (ω : ℂ) * (t : ℂ)) +
      (c : ℂ) * Complex.cosh (Complex.I * (ω : ℂ) * (t : ℂ)))).re =
      A / (2 * ω) * Real.sin (ω * t) + c * Real.cos (ω * t) := by
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have harg : Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  have hc : (A : ℂ) / (2 * (Complex.I * (ω : ℂ))) * ((Real.sin (ω * t) : ℂ) * Complex.I) +
      (c : ℂ) * (Real.cos (ω * t) : ℂ) =
      ((A / (2 * ω) * Real.sin (ω * t) + c * Real.cos (ω * t) : ℝ) : ℂ) := by
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    push_cast; field_simp
  rw [hc, Complex.ofReal_re]

/-- For positive in-plane discriminant, `alpha3DReal J` is strictly positive and
`streamline3DInPlaneX` reduces to the real hyperbolic $\sinh$ and $\cosh$ expression. -/
theorem streamline3DInPlaneX_eq_real_of_discriminant_pos {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hΔ : 0 < inPlaneDiscriminant3D J) (c₁ c₂ t : ℝ) :
    0 < alpha3DReal J ∧
      streamline3DInPlaneX J (alpha3DComplex J) c₁ c₂ t =
        Real.exp (gamma3D J * t) *
          ((2 * c₂ * J 0 2 + c₁ * (J 0 0 - J 2 2)) / (2 * alpha3DReal J) *
              Real.sinh (alpha3DReal J * t) +
            c₁ * Real.cosh (alpha3DReal J * t)) := by
  refine ⟨by rw [alpha3DReal_apply]; exact half_pos (Real.sqrt_pos.mpr hΔ), ?_⟩
  rw [streamline3DInPlaneX_def, alpha3DComplex_eq_real hΔ.le, complex_hyp_re_of_real]

/-- For positive in-plane discriminant, `streamline3DInPlaneZ` reduces to the real hyperbolic
$\sinh$ and $\cosh$ expression. -/
theorem streamline3DInPlaneZ_eq_real_of_discriminant_pos {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hΔ : 0 < inPlaneDiscriminant3D J) (c₁ c₂ t : ℝ) :
    streamline3DInPlaneZ J (alpha3DComplex J) c₁ c₂ t =
      Real.exp (gamma3D J * t) *
        ((2 * c₁ * J 2 0 + c₂ * (J 2 2 - J 0 0)) / (2 * alpha3DReal J) *
            Real.sinh (alpha3DReal J * t) +
          c₂ * Real.cosh (alpha3DReal J * t)) := by
  rw [streamline3DInPlaneZ_def, alpha3DComplex_eq_real hΔ.le, complex_hyp_re_of_real]

/-- For strictly negative in-plane discriminant $\Delta < 0$ with angular frequency
$\omega = \sqrt{-\Delta} / 2 > 0$, `streamline3DInPlaneX` reduces to the real trigonometric
spiral/ellipse expression in $\sin(\omega t)$ and $\cos(\omega t)$. -/
theorem streamline3DInPlaneX_eq_trig_of_discriminant_neg {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hΔ : inPlaneDiscriminant3D J < 0) (c₁ c₂ t : ℝ) :
    streamline3DInPlaneX J (alpha3DComplex J) c₁ c₂ t =
      Real.exp (gamma3D J * t) *
        ((2 * c₂ * J 0 2 + c₁ * (J 0 0 - J 2 2)) /
            (2 * (Real.sqrt (-inPlaneDiscriminant3D J) / 2)) *
            Real.sin ((Real.sqrt (-inPlaneDiscriminant3D J) / 2) * t) +
          c₁ * Real.cos ((Real.sqrt (-inPlaneDiscriminant3D J) / 2) * t)) := by
  rw [streamline3DInPlaneX_def, alpha3DComplex_eq_I_mul hΔ,
    complex_hyp_re_of_imag _ _ _ _ (half_pos (Real.sqrt_pos.mpr (neg_pos.mpr hΔ))).ne']

/-- For strictly negative in-plane discriminant $\Delta < 0$ with angular frequency
$\omega = \sqrt{-\Delta} / 2 > 0$, `streamline3DInPlaneZ` reduces to the real trigonometric
spiral/ellipse expression in $\sin(\omega t)$ and $\cos(\omega t)$. -/
theorem streamline3DInPlaneZ_eq_trig_of_discriminant_neg {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hΔ : inPlaneDiscriminant3D J < 0) (c₁ c₂ t : ℝ) :
    streamline3DInPlaneZ J (alpha3DComplex J) c₁ c₂ t =
      Real.exp (gamma3D J * t) *
        ((2 * c₁ * J 2 0 + c₂ * (J 2 2 - J 0 0)) /
            (2 * (Real.sqrt (-inPlaneDiscriminant3D J) / 2)) *
            Real.sin ((Real.sqrt (-inPlaneDiscriminant3D J) / 2) * t) +
          c₂ * Real.cos ((Real.sqrt (-inPlaneDiscriminant3D J) / 2) * t)) := by
  rw [streamline3DInPlaneZ_def, alpha3DComplex_eq_I_mul hΔ,
    complex_hyp_re_of_imag _ _ _ _ (half_pos (Real.sqrt_pos.mpr (neg_pos.mpr hΔ))).ne']

private def inPlaneComplexCoord (a b d : ℝ) (α : ℂ) (c₁ c₂ t : ℝ) : ℂ :=
  Complex.exp ((((a + d) / 2 : ℝ) : ℂ) * (t : ℂ)) *
    ((((2 * c₂ * b + c₁ * (a - d) : ℝ) : ℂ) / (2 * α)) * Complex.sinh (α * (t : ℂ)) +
      (c₁ : ℂ) * Complex.cosh (α * (t : ℂ)))

private lemma inPlaneComplexCoord_re (a b d : ℝ) (α : ℂ) (c₁ c₂ t : ℝ) :
    (inPlaneComplexCoord a b d α c₁ c₂ t).re =
      Real.exp ((a + d) / 2 * t) *
        ((((2 * c₂ * b + c₁ * (a - d) : ℝ) : ℂ) / (2 * α) * Complex.sinh (α * (t : ℂ)) +
          (c₁ : ℂ) * Complex.cosh (α * (t : ℂ)))).re := by
  have hexp : Complex.exp ((((a + d) / 2 : ℝ) : ℂ) * (t : ℂ)) =
      (Real.exp ((a + d) / 2 * t) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_exp]
  simp only [inPlaneComplexCoord, hexp, Complex.re_ofReal_mul]

private lemma hasDerivAt_const_mul_ofReal (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by
  have htC : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h := htC.const_mul z; rwa [mul_one] at h

private lemma hasDerivAt_inPlaneComplexCoord_re {a b c d : ℝ} {α : ℂ} (hα : α ≠ 0)
    (hαsq : α ^ 2 = (((a - d) ^ 2 + 4 * b * c : ℝ) : ℂ) / 4) (c₁ c₂ t : ℝ) :
    HasDerivAt (fun s ↦ (inPlaneComplexCoord a b d α c₁ c₂ s).re)
      (a * (inPlaneComplexCoord a b d α c₁ c₂ t).re +
        b * (inPlaneComplexCoord d c a α c₂ c₁ t).re) t := by
  have hexp := (hasDerivAt_const_mul_ofReal (((a + d) / 2 : ℝ) : ℂ) t).cexp
  have hsinh : HasDerivAt (fun s : ℝ ↦ Complex.sinh (α * (s : ℂ)))
      (Complex.cosh (α * (t : ℂ)) * α) t := by
    have h := (Complex.hasDerivAt_sinh (α * (t : ℂ))).scomp_of_eq t
      (hasDerivAt_const_mul_ofReal α t) rfl
    rw [smul_eq_mul, mul_comm] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hcosh : HasDerivAt (fun s : ℝ ↦ Complex.cosh (α * (s : ℂ)))
      (Complex.sinh (α * (t : ℂ)) * α) t := by
    have h := (Complex.hasDerivAt_cosh (α * (t : ℂ))).scomp_of_eq t
      (hasDerivAt_const_mul_ofReal α t) rfl
    rw [smul_eq_mul, mul_comm] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hprod : HasDerivAt (inPlaneComplexCoord a b d α c₁ c₂)
      ((a : ℂ) * inPlaneComplexCoord a b d α c₁ c₂ t +
        (b : ℂ) * inPlaneComplexCoord d c a α c₂ c₁ t) t := by
    refine (hexp.mul ((hsinh.const_mul _).add (hcosh.const_mul _))).congr_deriv ?_
    simp only [inPlaneComplexCoord, Pi.add_apply]
    have hexp_eq : Complex.exp ((((d + a) / 2 : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp ((((a + d) / 2 : ℝ) : ℂ) * (t : ℂ)) := by congr 2; push_cast; ring
    rw [hexp_eq]
    generalize Complex.exp ((((a + d) / 2 : ℝ) : ℂ) * (t : ℂ)) = E,
      Complex.sinh (α * (t : ℂ)) = S, Complex.cosh (α * (t : ℂ)) = C
    have htwoα : (2 : ℂ) * α ≠ 0 := mul_ne_zero two_ne_zero hα
    apply mul_left_cancel₀ htwoα; push_cast at hαsq ⊢
    have hd1 := mul_div_cancel₀ (2 * (c₂ : ℂ) * (b : ℂ) + (c₁ : ℂ) * ((a : ℂ) - (d : ℂ))) htwoα
    have hd2 := mul_div_cancel₀ (2 * (c₁ : ℂ) * (c : ℂ) + (c₂ : ℂ) * ((d : ℂ) - (a : ℂ))) htwoα
    linear_combination
      (E * ((a : ℂ) + (d : ℂ)) / 2 * S + E * C * α - (a : ℂ) * E * S) * hd1 -
        (b : ℂ) * E * S * hd2 + 2 * (c₁ : ℂ) * E * S * hαsq
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
  refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.re_ofReal_mul]

private lemma hasDerivAt_vec3 {x y z : ℝ → ℝ} {x' y' z' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![x s, y s, z s])
      (WithLp.toLp 2 ![x', y', z']) t := by
  have hdecomp : ∀ a b c : ℝ,
      (WithLp.toLp 2 ![a, b, c] : Euclid3) =
        a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 +
          c • EuclideanSpace.single 2 1 := by
    intro a b c; ext i; fin_cases i <;> simp
  rw [hdecomp x' y' z']
  exact (((hx.smul_const _).add (hy.smul_const _)).add (hz.smul_const _)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ hdecomp (x s) (y s) (z s))

/-- For any $3 \times 3$ Jacobian $J$ with invariant plane $y = 0$ ($J_{10} = J_{12} = 0$) and
nonzero in-plane discriminant, the exact complex-unified trajectory $(x(t), 0, z(t))$ starts at
$(c_1, 0, c_2)$ and solves $d\mathbf{r}/dt = J \mathbf{r}$ on $\mathbb{R}$. -/
theorem streamline3D_inPlane_isStreamline {J : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : J 1 0 = 0) (h12 : J 1 2 = 0) (hΔ : inPlaneDiscriminant3D J ≠ 0) (c₁ c₂ : ℝ) :
    let α := alpha3DComplex J
    let r : ℝ → Euclid3 := fun t ↦
      WithLp.toLp 2 ![streamline3DInPlaneX J α c₁ c₂ t, 0, streamline3DInPlaneZ J α c₁ c₂ t]
    r 0 = WithLp.toLp 2 ![c₁, 0, c₂] ∧
      IsStreamline3D (fun p ↦ WithLp.toLp 2 (J.mulVec p.ofLp)) r univ := by
  intro α r
  have hα : α ≠ 0 := (alpha3DComplex_ne_zero_iff J).mpr hΔ
  have hαsq : α ^ 2 = (((J 0 0 - J 2 2) ^ 2 + 4 * J 0 2 * J 2 0 : ℝ) : ℂ) / 4 := by
    rw [← inPlaneDiscriminant3D_apply]; exact alpha3DComplex_sq J
  have hαsq' : α ^ 2 = (((J 2 2 - J 0 0) ^ 2 + 4 * J 2 0 * J 0 2 : ℝ) : ℂ) / 4 := by
    rw [hαsq]; congr 2; ring
  have hXeq : ∀ s, streamline3DInPlaneX J α c₁ c₂ s =
      (inPlaneComplexCoord (J 0 0) (J 0 2) (J 2 2) α c₁ c₂ s).re := fun s ↦ by
    rw [streamline3DInPlaneX_def, gamma3D_apply, inPlaneComplexCoord_re]
  have hZeq : ∀ s, streamline3DInPlaneZ J α c₁ c₂ s =
      (inPlaneComplexCoord (J 2 2) (J 2 0) (J 0 0) α c₂ c₁ s).re := fun s ↦ by
    rw [streamline3DInPlaneZ_def, gamma3D_apply, inPlaneComplexCoord_re]
    have hadd : (J 2 2 + J 0 0) / 2 = (J 0 0 + J 2 2) / 2 := by ring
    rw [hadd]
  refine ⟨by ext i; fin_cases i <;> simp [r, streamline3DInPlaneX_def, streamline3DInPlaneZ_def],
    ?_⟩
  rw [isStreamline3D_iff]; intro t _
  have hx : HasDerivAt (fun s ↦ streamline3DInPlaneX J α c₁ c₂ s)
      (J 0 0 * streamline3DInPlaneX J α c₁ c₂ t +
        J 0 2 * streamline3DInPlaneZ J α c₁ c₂ t) t := by
    simp only [hXeq, hZeq]; exact hasDerivAt_inPlaneComplexCoord_re hα hαsq c₁ c₂ t
  have hz : HasDerivAt (fun s ↦ streamline3DInPlaneZ J α c₁ c₂ s)
      (J 2 0 * streamline3DInPlaneX J α c₁ c₂ t +
        J 2 2 * streamline3DInPlaneZ J α c₁ c₂ t) t := by
    have hz0 := hasDerivAt_inPlaneComplexCoord_re hα hαsq' c₂ c₁ t
    simp only [← hXeq, ← hZeq] at hz0; exact hz0.congr_deriv (add_comm _ _)
  refine (hasDerivAt_vec3 hx (hasDerivAt_const t (0 : ℝ)) hz).congr_deriv ?_
  ext i; fin_cases i <;> simp [r, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h10, h12]

/-- For any trace-free $3 \times 3$ Jacobian $J$ with invariant plane $y = 0$ ($J_{10} = J_{12} =
0$) and nonzero in-plane discriminant (covering saddles, nodes, foci, and centers), the exact
complex-unified curve $(x(t), 0, z(t))$ starts at $(c_1, 0, c_2)$ and solves the 3D linear
streamline system $d\mathbf{r}/dt = J \mathbf{r}$ on $\mathbb{R}$, while every transversal mode
$y(t) = c_y \exp(-2\gamma t)$ satisfies $dy/dt = J_{11} y(t)$. -/
theorem streamline3D_invariantPlane_isStreamline {J : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : J 1 0 = 0) (h12 : J 1 2 = 0) (htr : J.trace = 0)
    (hΔ : inPlaneDiscriminant3D J ≠ 0) (c₁ c₂ c_y : ℝ) :
    let α := alpha3DComplex J
    let r : ℝ → Euclid3 := fun t ↦
      WithLp.toLp 2 ![streamline3DInPlaneX J α c₁ c₂ t, 0, streamline3DInPlaneZ J α c₁ c₂ t]
    let y : ℝ → ℝ := fun t ↦ c_y * Real.exp (-2 * gamma3D J * t)
    r 0 = WithLp.toLp 2 ![c₁, 0, c₂] ∧
      IsStreamline3D (fun p ↦ WithLp.toLp 2 (J.mulVec p.ofLp)) r univ ∧
      ∀ t : ℝ, HasDerivAt y (J 1 1 * y t) t := by
  intro α r y
  obtain ⟨hr0, hr⟩ := streamline3D_inPlane_isStreamline h10 h12 hΔ c₁ c₂
  obtain ⟨_, _, hJ11⟩ := gamma3D_eq_neg_half_syy htr
  refine ⟨hr0, hr, fun t ↦ ?_⟩
  have hexp : HasDerivAt y (c_y * (Real.exp (-2 * gamma3D J * t) * (-2 * gamma3D J))) t :=
    (hasDerivAt_linear_scale (-2 * gamma3D J) t).exp.const_mul c_y
  refine hexp.congr_deriv ?_
  simp only [y, hJ11]; ring

end Papers.arxiv_2205_03482
