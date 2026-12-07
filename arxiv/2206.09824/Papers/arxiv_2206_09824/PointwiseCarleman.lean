module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh P. N. Le, Thuy T. Le, Loc H. Nguyen,
   "The Carleman convexification method for Hamilton-Jacobi equations on the whole space",
   arXiv:2206.09824, https://arxiv.org/abs/2206.09824, DOI:
   https://doi.org/10.1016/j.camwa.2024.02.021. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_09824.PointwiseCarlemanDefs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient

/-!
# Pointwise Carleman Estimate for Divergence-Form Elliptic Operators

Establishes the pointwise Carleman estimate and flux vector field bound for second-order
divergence-form uniformly elliptic operators $\mathrm{div}(A(\mathbf{x})\nabla u(\mathbf{x}))$
with radial exponential weights $e^{2\lambda \|\mathbf{x} - \mathbf{x}_0\|^{-\beta}}$, building on
the operator definitions and initial conjugation estimates in
`Papers.arxiv_2206_09824.PointwiseCarlemanDefs` under standard Lean axioms.

## Main declarations

* `theorem_3_1_pointwise_carleman`: pointwise Carleman lower bound and $C^1$ flux vector field
  norm bound on $\overline{\Omega}$ for $C^2$ functions and uniformly elliptic $C^2$ matrix
  fields.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.09824v1`), Section 3, Theorem 3.1
(Eqs. (3.3)–(3.4), `main.tex` lines 478–497), and Steps 3–5 of its proof.

## Formalization Notes

* In `main.tex` line 480 (`arXiv:2206.09824v1`), Theorem 3.1 states that $\beta_0 > 0$ depends only
  on $\|A\|_{C^1(\overline{\Omega})}$ and $\Lambda$. As reflected in Steps 3–5 of the paper's own
  proof and in Corollary 3.1, $\beta_0$ also depends on $(\Omega, \mathbf{x}_0, d)$ (and
  $\|A\|_{C^2(\overline{\Omega})}$); `not_theorem_3_1_beta0_indep_of_domain` in
  `Papers.arxiv_2206_09824.Beta0Counterexample` refutes domain/observation-point uniformity of
  $\beta_0$ even at fixed $d = 2$, $\Lambda = 2$, and $\|A\|_{C^1} \le 4$. Accordingly,
  `theorem_3_1_pointwise_carleman` quantifies `∃ β₀ > 0` inside the binders for $\Omega$,
  $\mathbf{x}_0$, $A$, $\Lambda$, and $d$.
* See `Papers.arxiv_2206_09824.IntegralCarleman` (`not_theorem_3_1_at_frontier`) for the
  requirement $\mathbf{x}_0 \notin \overline{\Omega}$ (`main.tex` line 471).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09824

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

section CarlemanHelpers

variable {d : ℕ}

private def carlemanAuxQ (x₀ : EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ⟪y - x₀, A y (y - x₀)⟫_ℝ • A y (y - x₀)

private def carlemanAuxS (x₀ : EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  divVec (fun z ↦ A z (z - x₀)) y • A y (y - x₀)

private def carlemanAuxP (lam β : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (-(β + 2) * (carlemanRadius x₀ y) ^ (-β - 4) +
      lam * β * (carlemanRadius x₀ y) ^ (-2 * β - 4)) • carlemanAuxQ x₀ A y +
    (carlemanRadius x₀ y) ^ (-β - 2) • carlemanAuxS x₀ A y

private lemma contDiffAt_divVec_of_contDiff
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 2 F) (y : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ 1 (divVec F) y := by
  have heq : divVec F = fun z ↦ ∑ i : Fin d,
      ⟪fderiv ℝ F z (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
    ext z
    rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp [EuclideanSpace.basisFun_apply]
  rw [heq]
  refine Finset.induction_on Finset.univ contDiffAt_const fun i s hi ih ↦ ?_
  simp only [Finset.sum_insert hi]
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) y := hF.contDiffAt.fderiv_right (m := 1) (by decide)
  have h2 : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ F z (EuclideanSpace.single i (1 : ℝ))) y :=
    h1.clm_apply contDiffAt_const
  exact (h2.inner ℝ contDiffAt_const).add ih

private lemma contDiff_carlemanAuxQ {x₀ : EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA_cd : ContDiff ℝ 2 A) :
    ContDiff ℝ 2 (carlemanAuxQ x₀ A) := by
  have hAsub : ContDiff ℝ 2 (fun z ↦ A z (z - x₀)) :=
    hA_cd.clm_apply (contDiff_id.sub contDiff_const)
  exact ((contDiff_id.sub contDiff_const).inner ℝ hAsub).smul hAsub

private lemma contDiff_carlemanAuxS {x₀ : EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA_cd : ContDiff ℝ 2 A) :
    ContDiff ℝ 1 (carlemanAuxS x₀ A) := by
  have hAsub : ContDiff ℝ 2 (fun z ↦ A z (z - x₀)) :=
    hA_cd.clm_apply (contDiff_id.sub contDiff_const)
  have hdiv : ContDiff ℝ 1 (divVec (fun z ↦ A z (z - x₀))) :=
    contDiff_iff_contDiffAt.mpr fun y ↦ contDiffAt_divVec_of_contDiff hAsub y
  exact hdiv.smul (hAsub.of_le (by decide))

private lemma contDiffAt_carlemanAuxP (lam β : ℝ) {x₀ y : EuclideanSpace ℝ (Fin d)}
    (hy : y ≠ x₀)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA_cd : ContDiff ℝ 2 A) :
    ContDiffAt ℝ 1 (carlemanAuxP lam β x₀ A) y := by
  have hf : ContDiffAt ℝ 1
      (fun z ↦ -(β + 2) * (carlemanRadius x₀ z) ^ (-β - 4) +
        lam * β * (carlemanRadius x₀ z) ^ (-2 * β - 4)) y :=
    ((contDiffAt_const.mul (contDiffAt_carlemanRadius_rpow hy (-β - 4))).add
      (contDiffAt_const.mul (contDiffAt_carlemanRadius_rpow hy (-2 * β - 4)))).of_le
        (by norm_num)
  have hQ : ContDiffAt ℝ 1 (carlemanAuxQ x₀ A) y :=
    ((contDiff_carlemanAuxQ hA_cd).of_le (by decide)).contDiffAt
  have hS : ContDiffAt ℝ 1 (carlemanAuxS x₀ A) y :=
    (contDiff_carlemanAuxS hA_cd).contDiffAt
  exact (hf.smul hQ).add
    (((contDiffAt_carlemanRadius_rpow hy (-β - 2)).of_le (by norm_num)).smul hS)

private lemma divVec_const_smul_fun (c : ℝ)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) :
    divVec (fun y ↦ c • F y) x = c * divVec F x := by
  rw [divVec_smul_fun (differentiableAt_const c) hF]
  have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
    simp [gradient]
  rw [hg0, inner_zero_left, zero_add]

private lemma divVec_uraw_shape (a b : ℝ)
    {F G H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (hH : DifferentiableAt ℝ H x) :
    divVec (fun y ↦ a • (b • F y + G y + H y)) x =
      a * (b * divVec F x + (divVec G x + divVec H x)) := by
  have hbF : DifferentiableAt ℝ (fun y ↦ b • F y) x := hF.const_smul b
  have hbFG : DifferentiableAt ℝ (fun y ↦ b • F y + G y) x := hbF.add hG
  have hall : DifferentiableAt ℝ (fun y ↦ b • F y + G y + H y) x := hbFG.add hH
  rw [divVec_const_smul_fun a hall, divVec_add hbFG hH, divVec_add hbF hG,
    divVec_const_smul_fun b hF, add_assoc]

/-! #### Step 3: Divergence Estimate for the Radial Auxiliary Field $I_2$ -/

private lemma step3_div_identity (lam β : ℝ) {x₀ x : EuclideanSpace ℝ (Fin d)} (hxne : x ≠ x₀)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA_cd : ContDiff ℝ 2 A) (hA_symm : ∀ ξ η, ⟪A x ξ, η⟫_ℝ = ⟪ξ, A x η⟫_ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_diff : DifferentiableAt ℝ v x) :
    divVec (fun y ↦ (lam * β * (v y) ^ 2) • carlemanAuxP lam β x₀ A y) x =
      2 * carlemanHalfWeight lam β x₀ x * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
        ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x +
      lam * β * (v x) ^ 2 * divVec (carlemanAuxP lam β x₀ A) x := by
  have hP_cd : ContDiffAt ℝ 1 (carlemanAuxP lam β x₀ A) x :=
    contDiffAt_carlemanAuxP lam β hxne hA_cd
  have hvsq_diff : DifferentiableAt ℝ (fun y ↦ lam * β * (v y) ^ 2) x :=
    (hv_diff.pow 2).const_mul (lam * β)
  rw [divVec_smul_fun hvsq_diff (hP_cd.differentiableAt one_ne_zero)]
  have hgrad_vsq :
      gradient (fun y ↦ lam * β * (v y) ^ 2) x = (2 * lam * β * v x) • gradient v x := by
    have h1 : (fun y ↦ lam * β * (v y) ^ 2) = (lam * β) • fun y ↦ v y * v y := by
      ext y; simp [sq, smul_eq_mul]
    rw [h1, TauCeti.gradient_const_smul, gradient_mul hv_diff hv_diff, ← add_smul, smul_smul]
    congr 1; simp; ring
  rw [hgrad_vsq, real_inner_smul_left,
    divVec_elliptic_carlemanNegHalfWeight lam β hxne hA_cd.contDiffAt]
  dsimp only [carlemanAuxP, carlemanAuxQ, carlemanAuxS]
  simp only [inner_add_right, real_inner_smul_right]
  have hsym : ⟪gradient v x, A x (x - x₀)⟫_ℝ = ⟪x - x₀, A x (gradient v x)⟫_ℝ := by
    rw [← hA_symm (gradient v x) (x - x₀), real_inner_comm]
  rw [hsym]
  have hw_cancel : carlemanHalfWeight lam β x₀ x * carlemanNegHalfWeight lam β x₀ x = 1 :=
    carlemanHalfWeight_mul_negHalfWeight lam β x₀ x
  have hrhs :
      2 * carlemanHalfWeight lam β x₀ x * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
        (lam * β * carlemanNegHalfWeight lam β x₀ x *
          ((-(β + 2) * carlemanRadius x₀ x ^ (-β - 4) +
              lam * β * carlemanRadius x₀ x ^ (-2 * β - 4)) *
            ⟪x - x₀, A x (x - x₀)⟫_ℝ +
            carlemanRadius x₀ x ^ (-β - 2) * divVec (fun z ↦ A z (z - x₀)) x)) =
      (carlemanHalfWeight lam β x₀ x * carlemanNegHalfWeight lam β x₀ x) *
        (2 * lam * β * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
          ((-(β + 2) * carlemanRadius x₀ x ^ (-β - 4) +
              lam * β * carlemanRadius x₀ x ^ (-2 * β - 4)) *
            ⟪x - x₀, A x (x - x₀)⟫_ℝ +
            carlemanRadius x₀ x ^ (-β - 2) * divVec (fun z ↦ A z (z - x₀)) x)) := by ring
  rw [hrhs, hw_cancel, one_mul]
  ring

private lemma step3_pointwise_P_bounds {x₀ x : EuclideanSpace ℝ (Fin d)} (hxne : x ≠ x₀)
    {Λ : ℝ} (hΛ : 0 < Λ)
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hQ_cd : ContDiff ℝ 2 (carlemanAuxQ x₀ A)) (hS_cd : ContDiff ℝ 1 (carlemanAuxS x₀ A))
    (hquad_lower : Λ⁻¹ * (carlemanRadius x₀ x) ^ 2 ≤ ⟪x - x₀, A x (x - x₀)⟫_ℝ)
    {rmin R MQ' MdivQ' MS' MdivS' lam β : ℝ}
    (hrmin_pos : 0 < rmin) (hR_pos : 0 < R)
    (hMS_pos : 0 < MS') (hMdivS_pos : 0 < MdivS')
    (hrmin_le : rmin ≤ carlemanRadius x₀ x) (hr_le_R : carlemanRadius x₀ x ≤ R)
    (hMQ_le : ‖carlemanAuxQ x₀ A x‖ ≤ MQ')
    (hMdivQ_le : |divVec (carlemanAuxQ x₀ A) x| ≤ MdivQ')
    (hMS_le : ‖carlemanAuxS x₀ A x‖ ≤ MS')
    (hMdivS_le : |divVec (carlemanAuxS x₀ A) x| ≤ MdivS')
    (hlam_pos : 0 < lam) (hβ2 : 2 ≤ β)
    (hrβ_le_half_lam : (carlemanRadius x₀ x) ^ β ≤ lam / 2)
    (hβ_cerr :
      2 * Λ ^ 2 * ((5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MdivQ' +
        rmin⁻¹ ^ 2 * R * MS' + (1 / 4 : ℝ) * MdivS') ≤ β) :
    ((1 / 2 : ℝ) * Λ⁻¹ ^ 2) * lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) ≤
      -divVec (carlemanAuxP lam β x₀ A) x ∧
    ‖carlemanAuxP lam β x₀ A x‖ ≤
      ((5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MQ' + (1 / 2 : ℝ) * MS') *
        lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
  have hβ_pos : 0 < β := by linarith
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
  let f_coeff : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ -(β + 2) * (carlemanRadius x₀ y) ^ (-β - 4) +
      lam * β * (carlemanRadius x₀ y) ^ (-2 * β - 4)
  have hf_cd : ContDiffAt ℝ 1 f_coeff x :=
    ((contDiffAt_const.mul (contDiffAt_carlemanRadius_rpow hxne (-β - 4))).add
      (contDiffAt_const.mul (contDiffAt_carlemanRadius_rpow hxne (-2 * β - 4)))).of_le
        (by norm_num)
  have hdiv_P :
      divVec (carlemanAuxP lam β x₀ A) x =
        ⟪gradient f_coeff x, carlemanAuxQ x₀ A x⟫_ℝ +
          f_coeff x * divVec (carlemanAuxQ x₀ A) x +
          ⟪gradient (fun y ↦ (carlemanRadius x₀ y) ^ (-β - 2)) x, carlemanAuxS x₀ A x⟫_ℝ +
          (carlemanRadius x₀ x) ^ (-β - 2) * divVec (carlemanAuxS x₀ A) x := by
    have hP1 : DifferentiableAt ℝ (fun y ↦ f_coeff y • carlemanAuxQ x₀ A y) x :=
      (hf_cd.differentiableAt one_ne_zero).smul (hQ_cd.differentiable (by decide) x)
    have hP2 : DifferentiableAt ℝ
        (fun y ↦ (carlemanRadius x₀ y) ^ (-β - 2) • carlemanAuxS x₀ A y) x :=
      ((contDiffAt_carlemanRadius_rpow hxne (-β - 2)).differentiableAt (by simp)).smul
        (hS_cd.differentiable (by decide) x)
    change divVec (fun y ↦ f_coeff y • carlemanAuxQ x₀ A y +
      (carlemanRadius x₀ y) ^ (-β - 2) • carlemanAuxS x₀ A y) x = _
    rw [divVec_add hP1 hP2,
      divVec_smul_fun (hf_cd.differentiableAt one_ne_zero) (hQ_cd.differentiable (by decide) x),
      divVec_smul_fun ((contDiffAt_carlemanRadius_rpow hxne (-β - 2)).differentiableAt (by simp))
        (hS_cd.differentiable (by decide) x)]
    ring
  have hgrad_fcoeff :
      gradient f_coeff x =
        ((β + 2) * (β + 4) * (carlemanRadius x₀ x) ^ (-β - 6) -
          lam * β * (2 * β + 4) * (carlemanRadius x₀ x) ^ (-2 * β - 6)) • (x - x₀) := by
    have ht1 : DifferentiableAt ℝ ((-(β + 2)) • fun y ↦ (carlemanRadius x₀ y) ^ (-β - 4)) x :=
      ((contDiffAt_carlemanRadius_rpow hxne (-β - 4)).differentiableAt (by simp)).const_smul _
    have ht2 : DifferentiableAt ℝ ((lam * β) • fun y ↦ (carlemanRadius x₀ y) ^ (-2 * β - 4)) x :=
      ((contDiffAt_carlemanRadius_rpow hxne (-2 * β - 4)).differentiableAt (by simp)).const_smul _
    have hfeq : f_coeff =
        ((-(β + 2)) • fun y ↦ (carlemanRadius x₀ y) ^ (-β - 4)) +
          ((lam * β) • fun y ↦ (carlemanRadius x₀ y) ^ (-2 * β - 4)) := by
      ext y; simp [f_coeff, smul_eq_mul]
    rw [hfeq, TauCeti.gradient_add ht1 ht2, TauCeti.gradient_const_smul,
      TauCeti.gradient_const_smul, gradient_carlemanRadius_rpow hxne (-β - 4),
      gradient_carlemanRadius_rpow hxne (-2 * β - 4), smul_smul, smul_smul, ← add_smul]
    congr 1
    have h1 : (-β - 4 - 2 : ℝ) = -β - 6 := by ring
    have h2 : (-2 * β - 4 - 2 : ℝ) = -2 * β - 6 := by ring
    rw [h1, h2]; simp; ring
  have hquad_sq :
      Λ⁻¹ ^ 2 * (carlemanRadius x₀ x) ^ 4 ≤ ⟪x - x₀, carlemanAuxQ x₀ A x⟫_ℝ := by
    have hinner_Q : ⟪x - x₀, carlemanAuxQ x₀ A x⟫_ℝ = ⟪x - x₀, A x (x - x₀)⟫_ℝ ^ 2 := by
      dsimp only [carlemanAuxQ]; rw [real_inner_smul_right, sq]
    rw [hinner_Q]
    have hnonneg : 0 ≤ Λ⁻¹ * (carlemanRadius x₀ x) ^ 2 := by positivity
    calc Λ⁻¹ ^ 2 * (carlemanRadius x₀ x) ^ 4
        = (Λ⁻¹ * (carlemanRadius x₀ x) ^ 2) ^ 2 := by ring
      _ ≤ ⟪x - x₀, A x (x - x₀)⟫_ℝ ^ 2 := pow_le_pow_left₀ hnonneg hquad_lower 2
  have hr_split_6 :
      (carlemanRadius x₀ x) ^ (-β - 6) =
        (carlemanRadius x₀ x) ^ (-2 * β - 6) * (carlemanRadius x₀ x) ^ β := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hr_split_4 :
      (carlemanRadius x₀ x) ^ (-2 * β - 6) * (carlemanRadius x₀ x) ^ 4 =
        (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
    rw [← Real.rpow_natCast (carlemanRadius x₀ x) 4, ← Real.rpow_add hr_pos]
    congr 1; ring
  have hlead_coeff :
      lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 6) ≤
        lam * β * (2 * β + 4) * (carlemanRadius x₀ x) ^ (-2 * β - 6) -
          (β + 2) * (β + 4) * (carlemanRadius x₀ x) ^ (-β - 6) := by
    rw [hr_split_6]
    have hpos_r : 0 < (carlemanRadius x₀ x) ^ (-2 * β - 6) := Real.rpow_pos_of_pos hr_pos _
    have hpoly : 0 ≤ β ^ 2 + 2 * β - 8 := by
      calc (0 : ℝ) ≤ (β - 2) * (β + 4) := mul_nonneg (by linarith) (by linarith)
        _ = β ^ 2 + 2 * β - 8 := by ring
    have h1 : (β + 2) * (β + 4) * (carlemanRadius x₀ x) ^ β ≤
        (β + 2) * (β + 4) * (lam / 2) :=
      mul_le_mul_of_nonneg_left hrβ_le_half_lam (by positivity)
    have h2 : lam * β ^ 2 ≤
        lam * β * (2 * β + 4) - (β + 2) * (β + 4) * (carlemanRadius x₀ x) ^ β := by
      have hid : lam * β * (2 * β + 4) - (β + 2) * (β + 4) * (lam / 2) - lam * β ^ 2 =
          (lam / 2) * (β ^ 2 + 2 * β - 8) := by ring
      have hnn : 0 ≤ (lam / 2) * (β ^ 2 + 2 * β - 8) := mul_nonneg (by linarith) hpoly
      linarith
    calc lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 6)
        ≤ (lam * β * (2 * β + 4) - (β + 2) * (β + 4) * (carlemanRadius x₀ x) ^ β) *
            (carlemanRadius x₀ x) ^ (-2 * β - 6) :=
          mul_le_mul_of_nonneg_right h2 hpos_r.le
      _ = lam * β * (2 * β + 4) * (carlemanRadius x₀ x) ^ (-2 * β - 6) -
            (β + 2) * (β + 4) *
              ((carlemanRadius x₀ x) ^ (-2 * β - 6) * (carlemanRadius x₀ x) ^ β) := by ring
  have hlead_lower :
      Λ⁻¹ ^ 2 * lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) ≤
        -⟪gradient f_coeff x, carlemanAuxQ x₀ A x⟫_ℝ := by
    rw [hgrad_fcoeff, real_inner_smul_left]
    have hneg :
        -(((β + 2) * (β + 4) * (carlemanRadius x₀ x) ^ (-β - 6) -
          lam * β * (2 * β + 4) * (carlemanRadius x₀ x) ^ (-2 * β - 6)) *
            ⟪x - x₀, carlemanAuxQ x₀ A x⟫_ℝ) =
        (lam * β * (2 * β + 4) * (carlemanRadius x₀ x) ^ (-2 * β - 6) -
          (β + 2) * (β + 4) * (carlemanRadius x₀ x) ^ (-β - 6)) *
            ⟪x - x₀, carlemanAuxQ x₀ A x⟫_ℝ := by ring
    rw [hneg]
    have hnonneg1 : 0 ≤ lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 6) := by
      have := Real.rpow_pos_of_pos hr_pos (-2 * β - 6)
      positivity
    calc Λ⁻¹ ^ 2 * lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2)
        = (lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 6)) *
            (Λ⁻¹ ^ 2 * (carlemanRadius x₀ x) ^ 4) := by
          rw [← hr_split_4]; ring
      _ ≤ (lam * β * (2 * β + 4) * (carlemanRadius x₀ x) ^ (-2 * β - 6) -
            (β + 2) * (β + 4) * (carlemanRadius x₀ x) ^ (-β - 6)) *
              ⟪x - x₀, carlemanAuxQ x₀ A x⟫_ℝ :=
          mul_le_mul hlead_coeff hquad_sq (by positivity) (hnonneg1.trans hlead_coeff)
  have hr_inv2 : (carlemanRadius x₀ x) ^ (-2 : ℝ) ≤ rmin⁻¹ ^ 2 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr_pos.le,
      Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) (inv_anti₀ hrmin_pos hrmin_le) 2
  have hr_split_24 :
      (carlemanRadius x₀ x) ^ (-2 * β - 4) =
        (carlemanRadius x₀ x) ^ (-2 * β - 2) * (carlemanRadius x₀ x) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hr_split_14 :
      (carlemanRadius x₀ x) ^ (-β - 4) =
        (carlemanRadius x₀ x) ^ (-2 * β - 2) *
          ((carlemanRadius x₀ x) ^ (-2 : ℝ) * (carlemanRadius x₀ x) ^ β) := by
    rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]; congr 1; ring
  have hr_split_12 :
      (carlemanRadius x₀ x) ^ (-β - 2) =
        (carlemanRadius x₀ x) ^ (-2 * β - 2) * (carlemanRadius x₀ x) ^ β := by
    rw [← Real.rpow_add hr_pos]; congr 1; ring
  have hpos_r22 : 0 < (carlemanRadius x₀ x) ^ (-2 * β - 2) := Real.rpow_pos_of_pos hr_pos _
  have hfcoeff_abs :
      |f_coeff x| ≤ (5 / 2 : ℝ) * rmin⁻¹ ^ 2 * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
    dsimp only [f_coeff]
    have ht1 : |-(β + 2) * (carlemanRadius x₀ x) ^ (-β - 4)| ≤
        (3 / 2 : ℝ) * rmin⁻¹ ^ 2 * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
      rw [abs_mul, abs_neg, abs_of_pos (by linarith),
        abs_of_pos (Real.rpow_pos_of_pos hr_pos _), hr_split_14]
      have h1 : β + 2 ≤ 3 * β := by linarith
      have h2 : (carlemanRadius x₀ x) ^ (-2 : ℝ) * (carlemanRadius x₀ x) ^ β ≤
          rmin⁻¹ ^ 2 * (lam / 2) :=
        mul_le_mul hr_inv2 hrβ_le_half_lam (Real.rpow_pos_of_pos hr_pos _).le (by positivity)
      calc (β + 2) * ((carlemanRadius x₀ x) ^ (-2 * β - 2) *
            ((carlemanRadius x₀ x) ^ (-2 : ℝ) * (carlemanRadius x₀ x) ^ β))
          ≤ (3 * β) * ((carlemanRadius x₀ x) ^ (-2 * β - 2) * (rmin⁻¹ ^ 2 * (lam / 2))) := by
            refine mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hpos_r22.le)
              (by positivity) (by positivity)
        _ = (3 / 2 : ℝ) * rmin⁻¹ ^ 2 * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by ring
    have ht2 : |lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 4)| ≤
        rmin⁻¹ ^ 2 * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
      rw [abs_of_pos (by positivity), hr_split_24]
      calc lam * β * ((carlemanRadius x₀ x) ^ (-2 * β - 2) * (carlemanRadius x₀ x) ^ (-2 : ℝ))
          ≤ lam * β * ((carlemanRadius x₀ x) ^ (-2 * β - 2) * rmin⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_inv2 hpos_r22.le)
              (by positivity)
        _ = rmin⁻¹ ^ 2 * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by ring
    calc |-(β + 2) * (carlemanRadius x₀ x) ^ (-β - 4) +
          lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 4)|
        ≤ |-(β + 2) * (carlemanRadius x₀ x) ^ (-β - 4)| +
          |lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 4)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have herr1 :
      |f_coeff x * divVec (carlemanAuxQ x₀ A) x| ≤
        (5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MdivQ' * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
    rw [abs_mul]
    calc |f_coeff x| * |divVec (carlemanAuxQ x₀ A) x|
        ≤ ((5 / 2 : ℝ) * rmin⁻¹ ^ 2 * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2)) * MdivQ' :=
          mul_le_mul hfcoeff_abs hMdivQ_le (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have herr2 :
      |⟪gradient (fun y ↦ (carlemanRadius x₀ y) ^ (-β - 2)) x, carlemanAuxS x₀ A x⟫_ℝ +
        (carlemanRadius x₀ x) ^ (-β - 2) * divVec (carlemanAuxS x₀ A) x| ≤
        (rmin⁻¹ ^ 2 * R * MS' + (1 / 4 : ℝ) * MdivS') * lam * β *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
    rw [gradient_carlemanRadius_rpow hxne (-β - 2), real_inner_smul_left]
    have h1 :
        |(-β - 2) * (carlemanRadius x₀ x) ^ (-β - 2 - 2) * ⟪x - x₀, carlemanAuxS x₀ A x⟫_ℝ| ≤
          rmin⁻¹ ^ 2 * R * MS' * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
      have hexp : (-β - 2 - 2 : ℝ) = -β - 4 := by ring
      rw [hexp, abs_mul, abs_mul, show |-β - 2| = β + 2 by
        rw [show -β - 2 = -(β + 2) by ring, abs_neg, abs_of_pos (by linarith)],
        abs_of_pos (Real.rpow_pos_of_pos hr_pos _), hr_split_14]
      have hcs : |⟪x - x₀, carlemanAuxS x₀ A x⟫_ℝ| ≤ R * MS' := by
        calc |⟪x - x₀, carlemanAuxS x₀ A x⟫_ℝ|
            ≤ ‖x - x₀‖ * ‖carlemanAuxS x₀ A x‖ := abs_real_inner_le_norm _ _
          _ = carlemanRadius x₀ x * ‖carlemanAuxS x₀ A x‖ := rfl
          _ ≤ R * MS' := mul_le_mul hr_le_R hMS_le (norm_nonneg _) hR_pos.le
      have hb : β + 2 ≤ 2 * β := by linarith
      have hr2b : (carlemanRadius x₀ x) ^ (-2 : ℝ) * (carlemanRadius x₀ x) ^ β ≤
          rmin⁻¹ ^ 2 * (lam / 2) :=
        mul_le_mul hr_inv2 hrβ_le_half_lam (Real.rpow_pos_of_pos hr_pos _).le (by positivity)
      calc (β + 2) * ((carlemanRadius x₀ x) ^ (-2 * β - 2) *
            ((carlemanRadius x₀ x) ^ (-2 : ℝ) * (carlemanRadius x₀ x) ^ β)) *
              |⟪x - x₀, carlemanAuxS x₀ A x⟫_ℝ|
          ≤ (2 * β) * ((carlemanRadius x₀ x) ^ (-2 * β - 2) * (rmin⁻¹ ^ 2 * (lam / 2))) *
              (R * MS') := by
            refine mul_le_mul
              (mul_le_mul hb (mul_le_mul_of_nonneg_left hr2b hpos_r22.le)
                (by positivity) (by positivity))
              hcs (abs_nonneg _) (by positivity)
        _ = rmin⁻¹ ^ 2 * R * MS' * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by ring
    have h2 : |(carlemanRadius x₀ x) ^ (-β - 2) * divVec (carlemanAuxS x₀ A) x| ≤
        (1 / 4 : ℝ) * MdivS' * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr_pos _), hr_split_12]
      calc (carlemanRadius x₀ x) ^ (-2 * β - 2) * (carlemanRadius x₀ x) ^ β *
              |divVec (carlemanAuxS x₀ A) x|
          ≤ (carlemanRadius x₀ x) ^ (-2 * β - 2) * (lam / 2) * MdivS' :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrβ_le_half_lam hpos_r22.le) hMdivS_le
              (abs_nonneg _) (by positivity)
        _ ≤ (carlemanRadius x₀ x) ^ (-2 * β - 2) * (lam / 2) * MdivS' * (β / 2) :=
            le_mul_of_one_le_right (by positivity) (by linarith)
        _ = (1 / 4 : ℝ) * MdivS' * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by ring
    calc |(-β - 2) * (carlemanRadius x₀ x) ^ (-β - 2 - 2) * ⟪x - x₀, carlemanAuxS x₀ A x⟫_ℝ +
          (carlemanRadius x₀ x) ^ (-β - 2) * divVec (carlemanAuxS x₀ A) x|
        ≤ |(-β - 2) * (carlemanRadius x₀ x) ^ (-β - 2 - 2) * ⟪x - x₀, carlemanAuxS x₀ A x⟫_ℝ| +
          |(carlemanRadius x₀ x) ^ (-β - 2) * divVec (carlemanAuxS x₀ A) x| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hdivP_lower :
      ((1 / 2 : ℝ) * Λ⁻¹ ^ 2) * lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) ≤
        -divVec (carlemanAuxP lam β x₀ A) x := by
    have hΛ_ne : Λ ≠ 0 := hΛ.ne'
    have hcerr_le :
        (5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MdivQ' + rmin⁻¹ ^ 2 * R * MS' + (1 / 4 : ℝ) * MdivS' ≤
          (1 / 2 : ℝ) * Λ⁻¹ ^ 2 * β := by
      calc (5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MdivQ' + rmin⁻¹ ^ 2 * R * MS' + (1 / 4 : ℝ) * MdivS'
          = (1 / 2 : ℝ) * Λ⁻¹ ^ 2 *
              (2 * Λ ^ 2 * ((5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MdivQ' +
                rmin⁻¹ ^ 2 * R * MS' + (1 / 4 : ℝ) * MdivS')) := by field_simp [hΛ_ne]
        _ ≤ (1 / 2 : ℝ) * Λ⁻¹ ^ 2 * β := mul_le_mul_of_nonneg_left hβ_cerr (by positivity)
    have hcerr_bound :
        ((5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MdivQ' + rmin⁻¹ ^ 2 * R * MS' + (1 / 4 : ℝ) * MdivS') *
            lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) ≤
          ((1 / 2 : ℝ) * Λ⁻¹ ^ 2) * lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
      calc ((5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MdivQ' + rmin⁻¹ ^ 2 * R * MS' + (1 / 4 : ℝ) * MdivS') *
              lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2)
          ≤ ((1 / 2 : ℝ) * Λ⁻¹ ^ 2 * β) * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcerr_le hlam_pos.le)
                hβ_pos.le) hpos_r22.le
        _ = ((1 / 2 : ℝ) * Λ⁻¹ ^ 2) * lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
          ring
    have h1 := le_abs_self (f_coeff x * divVec (carlemanAuxQ x₀ A) x)
    have h2 := le_abs_self
      (⟪gradient (fun y ↦ (carlemanRadius x₀ y) ^ (-β - 2)) x, carlemanAuxS x₀ A x⟫_ℝ +
        (carlemanRadius x₀ x) ^ (-β - 2) * divVec (carlemanAuxS x₀ A) x)
    have hsum :
        (5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MdivQ' * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) +
          (rmin⁻¹ ^ 2 * R * MS' + (1 / 4 : ℝ) * MdivS') * lam * β *
            (carlemanRadius x₀ x) ^ (-2 * β - 2) =
        ((5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MdivQ' + rmin⁻¹ ^ 2 * R * MS' + (1 / 4 : ℝ) * MdivS') *
          lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by ring
    have hhalf :
        Λ⁻¹ ^ 2 * lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) -
          ((1 / 2 : ℝ) * Λ⁻¹ ^ 2) * lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) =
        ((1 / 2 : ℝ) * Λ⁻¹ ^ 2) * lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by ring
    rw [hdiv_P]
    linarith
  have hP_norm :
      ‖carlemanAuxP lam β x₀ A x‖ ≤
        ((5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MQ' + (1 / 2 : ℝ) * MS') *
          lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
    dsimp only [carlemanAuxP]
    have h1 : ‖f_coeff x • carlemanAuxQ x₀ A x‖ ≤
        (5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MQ' * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |f_coeff x| * ‖carlemanAuxQ x₀ A x‖
          ≤ ((5 / 2 : ℝ) * rmin⁻¹ ^ 2 * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2)) * MQ' :=
            mul_le_mul hfcoeff_abs hMQ_le (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h2 : ‖(carlemanRadius x₀ x) ^ (-β - 2) • carlemanAuxS x₀ A x‖ ≤
        (1 / 2 : ℝ) * MS' * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _), hr_split_12]
      calc (carlemanRadius x₀ x) ^ (-2 * β - 2) * (carlemanRadius x₀ x) ^ β *
              ‖carlemanAuxS x₀ A x‖
          ≤ (carlemanRadius x₀ x) ^ (-2 * β - 2) * (lam / 2) * MS' :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrβ_le_half_lam hpos_r22.le) hMS_le
              (norm_nonneg _) (by positivity)
        _ ≤ (carlemanRadius x₀ x) ^ (-2 * β - 2) * (lam / 2) * MS' * β :=
            le_mul_of_one_le_right (by positivity) (by linarith)
        _ = (1 / 2 : ℝ) * MS' * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by ring
    have hdist :
        (5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MQ' * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) +
          (1 / 2 : ℝ) * MS' * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) =
        ((5 / 2 : ℝ) * rmin⁻¹ ^ 2 * MQ' + (1 / 2 : ℝ) * MS') *
          lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by ring
    have htri := norm_add_le (f_coeff x • carlemanAuxQ x₀ A x)
      ((carlemanRadius x₀ x) ^ (-β - 2) • carlemanAuxS x₀ A x)
    linarith
  exact ⟨hdivP_lower, hP_norm⟩

private lemma step3_estimate_I2
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {Λ : ℝ} {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : EllipticMatrixField Ω Λ A) (hA_cd : ContDiff ℝ 2 A) :
    ∃ β_s3 ≥ (2 : ℝ), ∃ C_P > 0,
      ∀ {β : ℝ}, β_s3 ≤ β →
      ∀ {lam : ℝ}, 2 * (domainRMax Ω x₀) ^ β ≤ lam →
      ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ},
        (∀ x ∈ closure Ω, ContDiffAt ℝ 2 v x) →
        ∀ x ∈ closure Ω,
          2 * carlemanHalfWeight lam β x₀ x * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
            ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x ≥
          divVec (fun y ↦ (lam * β * (v y) ^ 2) • carlemanAuxP lam β x₀ A y) x +
            ((1 / 2 : ℝ) * Λ⁻¹ ^ 2) * lam ^ 2 * β ^ 3 *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * (v x) ^ 2 ∧
          ‖carlemanAuxP lam β x₀ A x‖ ≤ C_P * lam * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
  have hΛ : 0 < Λ := (ellipticMatrixField_iff.mp hA).1
  have hrmin_pos : 0 < domainRMin Ω x₀ := domainRMin_pos hΩ_bdd hΩ_ne hx₀
  have hR_pos : 0 < domainRMax Ω x₀ :=
    hrmin_pos.trans_le (domainRMin_le_domainRMax hΩ_bdd hΩ_ne x₀)
  have hQ_cd : ContDiff ℝ 2 (carlemanAuxQ x₀ A) := contDiff_carlemanAuxQ hA_cd
  have hS_cd : ContDiff ℝ 1 (carlemanAuxS x₀ A) := contDiff_carlemanAuxS hA_cd
  obtain ⟨MQ, hMQ⟩ :=
    hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hQ_cd.continuous.continuousOn
  obtain ⟨MdivQ, hMdivQ⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn
    (continuous_divVec (hQ_cd.of_le (by decide))).continuousOn
  obtain ⟨MS, hMS⟩ :=
    hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hS_cd.continuous.continuousOn
  obtain ⟨MdivS, hMdivS⟩ :=
    hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn (continuous_divVec hS_cd).continuousOn
  let cerr := (5 / 2 : ℝ) * (domainRMin Ω x₀)⁻¹ ^ 2 * max MdivQ 1 +
    (domainRMin Ω x₀)⁻¹ ^ 2 * domainRMax Ω x₀ * max MS 1 + (1 / 4 : ℝ) * max MdivS 1
  refine ⟨max 2 (2 * Λ ^ 2 * cerr + 1), le_max_left _ _,
    (5 / 2 : ℝ) * (domainRMin Ω x₀)⁻¹ ^ 2 * max MQ 1 + (1 / 2 : ℝ) * max MS 1, by positivity,
    fun {β} hβ {lam} hlam {v} hv x hx ↦ ?_⟩
  have hβ2 : 2 ≤ β := (le_max_left _ _).trans hβ
  have hβ_pos : 0 < β := by linarith
  have hxne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
  have hRβ_pos : 0 < (domainRMax Ω x₀) ^ β := Real.rpow_pos_of_pos hR_pos β
  have hlam_pos : 0 < lam := by linarith
  have hrβ_le_half_lam : (carlemanRadius x₀ x) ^ β ≤ lam / 2 :=
    (Real.rpow_le_rpow hr_pos.le (le_domainRMax hΩ_bdd x₀ hx) hβ_pos.le).trans (by linarith)
  have hA_symm : ∀ ξ η, ⟪A x ξ, η⟫_ℝ = ⟪ξ, A x η⟫_ℝ := (ellipticMatrixField_iff.mp hA).2.2.1 x hx
  have hquad_lower : Λ⁻¹ * (carlemanRadius x₀ x) ^ 2 ≤ ⟪x - x₀, A x (x - x₀)⟫_ℝ := by
    rw [← hA_symm (x - x₀) (x - x₀), carlemanRadius_def]
    exact ((ellipticMatrixField_iff.mp hA).2.2.2 x hx (x - x₀)).1
  have hβ_cerr : 2 * Λ ^ 2 * cerr ≤ β := by
    have := (le_max_right _ _).trans hβ; linarith
  obtain ⟨hdivP_lower, hP_norm⟩ := step3_pointwise_P_bounds hxne hΛ hQ_cd hS_cd hquad_lower
    hrmin_pos hR_pos
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    (domainRMin_le x₀ hx) (le_domainRMax hΩ_bdd x₀ hx)
    ((hMQ x hx).trans (le_max_left _ _))
    ((Real.norm_eq_abs _ ▸ hMdivQ x hx).trans (le_max_left _ _))
    ((hMS x hx).trans (le_max_left _ _))
    ((Real.norm_eq_abs _ ▸ hMdivS x hx).trans (le_max_left _ _))
    hlam_pos hβ2 hrβ_le_half_lam hβ_cerr
  have hdiv_V₃ :=
    step3_div_identity lam β hxne hA_cd hA_symm ((hv x hx).differentiableAt (by decide))
  have hlbv_nn : 0 ≤ lam * β * (v x) ^ 2 :=
    mul_nonneg (mul_nonneg hlam_pos.le hβ_pos.le) (sq_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hdivP_lower hlbv_nn
  have hprod_eq :
      (lam * β * (v x) ^ 2) *
          (((1 / 2 : ℝ) * Λ⁻¹ ^ 2) * lam * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2)) =
        ((1 / 2 : ℝ) * Λ⁻¹ ^ 2) * lam ^ 2 * β ^ 3 *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * (v x) ^ 2 := by ring
  have hprod_neg :
      (lam * β * (v x) ^ 2) * (-divVec (carlemanAuxP lam β x₀ A) x) =
        -(lam * β * (v x) ^ 2 * divVec (carlemanAuxP lam β x₀ A) x) := by ring
  exact ⟨by linarith, hP_norm⟩

private lemma young_weighted_product {lam β r uval divval : ℝ}
    (hlam : 0 < lam) (hβ : 0 < β) (hr : 0 < r) (h1 : 1 ≤ lam * r ^ (-β)) :
    |uval| * |divval| ≤
      lam ^ 2 * β * r ^ (-2 * β - 2) * |uval| ^ 2 +
        (4 / (lam * β)) * r ^ (β + 2) * |divval| ^ 2 := by
  have hr_comb : r ^ (-2 * β - 2) * r ^ (β + 2) = r ^ (-β) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hlb_ne : lam * β ≠ 0 := by positivity
  set A := lam ^ 2 * β * r ^ (-2 * β - 2) * |uval| ^ 2
  set B := (4 / (lam * β)) * r ^ (β + 2) * |divval| ^ 2
  have hAB : 4 * A * B = 16 * (lam * r ^ (-β)) * (|uval| * |divval|) ^ 2 := by
    dsimp only [A, B]
    rw [← hr_comb]
    field_simp [hlb_ne]
    ring
  have hsq : (|uval| * |divval|) ^ 2 ≤ (A + B) ^ 2 := by
    calc (|uval| * |divval|) ^ 2
        ≤ 16 * (lam * r ^ (-β)) * (|uval| * |divval|) ^ 2 := by
          nlinarith [sq_nonneg (|uval| * |divval|)]
      _ = 4 * A * B := hAB.symm
      _ ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
  have hAB_nonneg : 0 ≤ A + B := by
    dsimp only [A, B]
    have := Real.rpow_pos_of_pos hr (-2 * β - 2)
    have := Real.rpow_pos_of_pos hr (β + 2)
    positivity
  nlinarith [abs_nonneg uval, abs_nonneg divval]

/-! #### Steps 4 and 5: Pointwise Conjugation Unwinding and Gradient Absorption -/

private lemma step4_pointwise_bound
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure Ω) (hx₀ : x₀ ∉ closure Ω)
    {Λ : ℝ} {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : EllipticMatrixField Ω Λ A)
    {C_I1 lam β : ℝ} (hC_I1 : 0 < C_I1) (hlam_pos : 0 < lam) (hβ_pos : 0 < β)
    (hβ_C8 : 4 * C_I1 ≤ ((1 / 2 : ℝ) * Λ⁻¹ ^ 2) * β)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hStep2_x :
      let v := fun y ↦ carlemanHalfWeight lam β x₀ y * u y
      2 * ⟪x - x₀, A x (gradient v x)⟫_ℝ * ellipticDivOp A v x ≥
        divVec (fun y ↦
          (2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ) • A y (gradient v y) -
            ⟪A y (gradient v y), gradient v y⟫_ℝ • A y (y - x₀)) x -
          C_I1 * ‖gradient v x‖ ^ 2)
    (hStep3_x :
      let v := fun y ↦ carlemanHalfWeight lam β x₀ y * u y
      2 * carlemanHalfWeight lam β x₀ x * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
        ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x ≥
      divVec (fun y ↦ (lam * β * (v y) ^ 2) • carlemanAuxP lam β x₀ A y) x +
        ((1 / 2 : ℝ) * Λ⁻¹ ^ 2) * lam ^ 2 * β ^ 3 *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * (v x) ^ 2) :
    let v := fun y ↦ carlemanHalfWeight lam β x₀ y * u y
    let V₁ := fun y ↦ (2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ) • A y (gradient v y)
    let V₂ := fun y ↦ ⟪A y (gradient v y), gradient v y⟫_ℝ • A y (y - x₀)
    let V₃ := fun y ↦ (lam * β * (v y) ^ 2) • carlemanAuxP lam β x₀ A y
    let C₆ : ℝ := (1 / 2 : ℝ) * Λ⁻¹ ^ 2
    let C₈ : ℝ := (1 / 2 : ℝ) * C₆
    let C₉ : ℝ := 2 * C_I1 + 1
    (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
        |ellipticDivOp A u x| ^ 2 / (2 * lam * β) ≥
      (divVec (fun y ↦ V₁ y - V₂ y) x + divVec V₃ x) +
        C₈ * lam ^ 2 * β ^ 3 * carlemanWeight lam β x₀ x *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 -
        C₉ * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 := by
  intro v V₁ V₂ V₃ C₆ C₈ C₉
  have hxne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
  have hS1 :
      (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
          |ellipticDivOp A u x| ^ 2 / (2 * lam * β) ≥
        2 * ⟪x - x₀, A x (gradient v x)⟫_ℝ * ellipticDivOp A v x +
          2 * carlemanHalfWeight lam β x₀ x * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
            ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x :=
    step1_conjugation_bound hx hx₀ hA hlam_pos hβ_pos hu.contDiffAt
  have hS2 :
      2 * ⟪x - x₀, A x (gradient v x)⟫_ℝ * ellipticDivOp A v x ≥
        divVec (fun y ↦ V₁ y - V₂ y) x - C_I1 * ‖gradient v x‖ ^ 2 :=
    hStep2_x
  have hv_sq : (v x) ^ 2 = carlemanWeight lam β x₀ x * |u x| ^ 2 := by
    dsimp only [v]
    rw [mul_pow, carlemanHalfWeight_sq, sq_abs]
  have hgrad_v :
      gradient v x =
        carlemanHalfWeight lam β x₀ x •
          ((-lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * u x) • (x - x₀) + gradient u x) := by
    dsimp only [v]
    rw [gradient_mul ((contDiffAt_carlemanHalfWeight lam β hxne).differentiableAt (by simp))
      (hu.differentiable (by decide) x),
      gradient_carlemanHalfWeight lam β hxne, smul_add, smul_smul, smul_smul]
    congr 1; ring
  have hgrad_v_sq :
      ‖gradient v x‖ ^ 2 ≤
        2 * carlemanWeight lam β x₀ x *
          (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            ‖gradient u x‖ ^ 2) := by
    rw [hgrad_v, norm_smul, Real.norm_eq_abs,
      abs_of_pos (carlemanHalfWeight_pos lam β x₀ x), mul_pow, carlemanHalfWeight_sq]
    set vec1 := (-lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * u x) • (x - x₀)
    set vec2 := gradient u x
    have htri : ‖vec1 + vec2‖ ^ 2 ≤ 2 * ‖vec1‖ ^ 2 + 2 * ‖vec2‖ ^ 2 := by
      have hsq1 : ‖vec1 + vec2‖ ^ 2 ≤ (‖vec1‖ + ‖vec2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le vec1 vec2) 2
      nlinarith [sq_nonneg (‖vec1‖ - ‖vec2‖)]
    have hvec1_sq :
        ‖vec1‖ ^ 2 = lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
      dsimp only [vec1]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos hlam_pos, abs_of_pos hβ_pos,
        abs_of_pos (Real.rpow_pos_of_pos hr_pos _), mul_pow, mul_pow, mul_pow]
      have hr_norm : ‖x - x₀‖ ^ 2 = (carlemanRadius x₀ x) ^ 2 := rfl
      have hr_pow : ((carlemanRadius x₀ x) ^ (-β - 2)) ^ 2 * (carlemanRadius x₀ x) ^ 2 =
          (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
        rw [← Real.rpow_natCast ((carlemanRadius x₀ x) ^ (-β - 2)) 2,
          ← Real.rpow_natCast (carlemanRadius x₀ x) 2,
          ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos]
        congr 1; norm_num; ring
      rw [hr_norm]
      calc (lam * β) ^ 2 * ((carlemanRadius x₀ x) ^ (-β - 2)) ^ 2 * |u x| ^ 2 *
              (carlemanRadius x₀ x) ^ 2
          = lam ^ 2 * β ^ 2 *
              (((carlemanRadius x₀ x) ^ (-β - 2)) ^ 2 * (carlemanRadius x₀ x) ^ 2) * |u x| ^ 2 := by
            ring
        _ = lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
            rw [hr_pow]
    calc carlemanWeight lam β x₀ x * ‖vec1 + vec2‖ ^ 2
        ≤ carlemanWeight lam β x₀ x * (2 * ‖vec1‖ ^ 2 + 2 * ‖vec2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htri (carlemanWeight_pos lam β x₀ x).le
      _ = 2 * carlemanWeight lam β x₀ x *
            (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
              ‖gradient u x‖ ^ 2) := by
          rw [hvec1_sq]; ring
  have hc1 : C_I1 * ‖gradient v x‖ ^ 2 ≤
      C_I1 * (2 * carlemanWeight lam β x₀ x *
        (lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
          ‖gradient u x‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hgrad_v_sq hC_I1.le
  have hc2 :
      C₈ * lam ^ 2 * β ^ 3 * carlemanWeight lam β x₀ x *
        (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 ≤
      (C₆ * β - 2 * C_I1) * lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
        (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
    have hcoeff : C₈ * β ≤ C₆ * β - 2 * C_I1 := by
      dsimp only [C₈, C₆] at hβ_C8 ⊢
      linarith
    have hnonneg : 0 ≤ lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
        (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
      have := carlemanWeight_pos lam β x₀ x
      have := Real.rpow_pos_of_pos hr_pos (-2 * β - 2)
      positivity
    calc C₈ * lam ^ 2 * β ^ 3 * carlemanWeight lam β x₀ x *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2
        = (C₈ * β) * (lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
            (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) := by ring
      _ ≤ (C₆ * β - 2 * C_I1) * (lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
            (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff hnonneg
      _ = _ := by ring
  have hc3 : 2 * C_I1 * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 ≤
      C₉ * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 := by
    dsimp only [C₉]
    nlinarith [(carlemanWeight_pos lam β x₀ x).le, sq_nonneg ‖gradient u x‖]
  have hS3' :
      2 * carlemanHalfWeight lam β x₀ x * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
        ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x ≥
      divVec V₃ x +
        C₆ * lam ^ 2 * β ^ 3 * carlemanWeight lam β x₀ x *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
    have hS3_raw :
        2 * carlemanHalfWeight lam β x₀ x * v x * ⟪x - x₀, A x (gradient v x)⟫_ℝ *
          ellipticDivOp A (carlemanNegHalfWeight lam β x₀) x ≥
        divVec V₃ x +
          C₆ * lam ^ 2 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * (v x) ^ 2 := hStep3_x
    have heq :
        C₆ * lam ^ 2 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * (v x) ^ 2 =
        C₆ * lam ^ 2 * β ^ 3 * carlemanWeight lam β x₀ x *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
      rw [hv_sq]; ring
    linarith
  linarith

private lemma step5_pointwise_bound
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x₀ x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure Ω) (hx₀ : x₀ ∉ closure Ω)
    {Λ : ℝ} {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : EllipticMatrixField Ω Λ A) (hA_cd : ContDiff ℝ 2 A)
    {MA lam β : ℝ} (hMA_x : ‖A x‖ ≤ MA) (hlam_pos : 0 < lam) (hβ2 : 2 ≤ β)
    (hrβ_le_half_lam : (carlemanRadius x₀ x) ^ β ≤ lam / 2)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u) :
    let U₁ := fun y ↦ (carlemanWeight lam β x₀ y * u y) • A y (gradient u y)
    let C₁₁ : ℝ := 2 * Λ * MA ^ 2
    4 * (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
        |ellipticDivOp A u x| ^ 2 / (lam * β) ≥
      -divVec U₁ x -
        (C₁₁ + 1) * lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
        (1 / (2 * Λ)) * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 := by
  intro U₁ C₁₁
  have hΛ : 0 < Λ := (ellipticMatrixField_iff.mp hA).1
  have hxne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
  have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
  have hβ_pos : 0 < β := by linarith
  have hA_symm : ∀ ξ η, ⟪A x ξ, η⟫_ℝ = ⟪ξ, A x η⟫_ℝ := (ellipticMatrixField_iff.mp hA).2.2.1 x hx
  have hA_ell : Λ⁻¹ * ‖gradient u x‖ ^ 2 ≤ ⟪A x (gradient u x), gradient u x⟫_ℝ :=
    ((ellipticMatrixField_iff.mp hA).2.2.2 x hx (gradient u x)).1
  have hW_diff : DifferentiableAt ℝ (carlemanWeight lam β x₀) x :=
    (contDiffAt_carlemanWeight lam β hxne).differentiableAt (by simp)
  have hu_diff : DifferentiableAt ℝ u x := hu.differentiable (by decide) x
  have hgu_diff : DifferentiableAt ℝ (gradient u) x :=
    (hu.contDiffAt.gradient_right (by norm_num)).differentiableAt one_ne_zero
  have hAgu_diff : DifferentiableAt ℝ (fun y ↦ A y (gradient u y)) x :=
    (hA_cd.differentiable (by decide) x).clm_apply hgu_diff
  have hdiv_U₁ :
      divVec U₁ x =
        carlemanWeight lam β x₀ x * ⟪gradient u x, A x (gradient u x)⟫_ℝ -
        2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * carlemanWeight lam β x₀ x *
          u x * ⟪x - x₀, A x (gradient u x)⟫_ℝ +
        carlemanWeight lam β x₀ x * u x * ellipticDivOp A u x := by
    dsimp only [U₁]
    rw [divVec_smul_fun (f := fun y ↦ carlemanWeight lam β x₀ y * u y)
        (hW_diff.mul hu_diff) hAgu_diff,
      gradient_mul hW_diff hu_diff, gradient_carlemanWeight lam β hxne,
      smul_smul, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ellipticDivOp_def]
    ring
  have hcross_U₁ :
      2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * u x * ⟪x - x₀, A x (gradient u x)⟫_ℝ ≤
        (1 / (2 * Λ)) * ‖gradient u x‖ ^ 2 +
          C₁₁ * lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
    have hcs_r : |⟪x - x₀, A x (gradient u x)⟫_ℝ| ≤
        carlemanRadius x₀ x * MA * ‖gradient u x‖ := by
      calc |⟪x - x₀, A x (gradient u x)⟫_ℝ|
          ≤ ‖x - x₀‖ * ‖A x (gradient u x)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x - x₀‖ * (‖A x‖ * ‖gradient u x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = carlemanRadius x₀ x * (‖A x‖ * ‖gradient u x‖) := rfl
        _ ≤ carlemanRadius x₀ x * (MA * ‖gradient u x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hMA_x (norm_nonneg _)) hr_pos.le
        _ = carlemanRadius x₀ x * MA * ‖gradient u x‖ := by ring
    have hprod_le :
        2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * u x * ⟪x - x₀, A x (gradient u x)⟫_ℝ ≤
          2 * ‖gradient u x‖ *
            (lam * β * MA * (carlemanRadius x₀ x) ^ (-β - 1) * |u x|) := by
      have hr_pow : (carlemanRadius x₀ x) ^ (-β - 2) * carlemanRadius x₀ x =
          (carlemanRadius x₀ x) ^ (-β - 1) := by
        conv_lhs => rhs; rw [← Real.rpow_one (carlemanRadius x₀ x)]
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      have habs_le :
          2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * u x * ⟪x - x₀, A x (gradient u x)⟫_ℝ ≤
            2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * |u x| *
              |⟪x - x₀, A x (gradient u x)⟫_ℝ| := by
        have h1 := le_abs_self (u x * ⟪x - x₀, A x (gradient u x)⟫_ℝ)
        rw [abs_mul] at h1
        have hnonneg : 0 ≤ 2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) := by
          have := Real.rpow_pos_of_pos hr_pos (-β - 2); positivity
        calc 2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * u x * ⟪x - x₀, A x (gradient u x)⟫_ℝ
            = (2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2)) *
                (u x * ⟪x - x₀, A x (gradient u x)⟫_ℝ) := by ring
          _ ≤ (2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2)) *
                (|u x| * |⟪x - x₀, A x (gradient u x)⟫_ℝ|) :=
              mul_le_mul_of_nonneg_left h1 hnonneg
          _ = _ := by ring
      calc 2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * u x * ⟪x - x₀, A x (gradient u x)⟫_ℝ
          ≤ 2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * |u x| *
              (carlemanRadius x₀ x * MA * ‖gradient u x‖) :=
            habs_le.trans (mul_le_mul_of_nonneg_left hcs_r (by
              have := Real.rpow_pos_of_pos hr_pos (-β - 2); positivity))
        _ = 2 * ‖gradient u x‖ *
              (lam * β * MA *
                ((carlemanRadius x₀ x) ^ (-β - 2) * carlemanRadius x₀ x) * |u x|) := by ring
        _ = 2 * ‖gradient u x‖ *
              (lam * β * MA * (carlemanRadius x₀ x) ^ (-β - 1) * |u x|) := by rw [hr_pow]
    set X1 := ‖gradient u x‖
    set Y1 := lam * β * MA * (carlemanRadius x₀ x) ^ (-β - 1) * |u x|
    have hamgm : 2 * X1 * Y1 ≤ (1 / (2 * Λ)) * X1 ^ 2 + 2 * Λ * Y1 ^ 2 := by
      have hΛ_ne : Λ ≠ 0 := hΛ.ne'
      have hid : (1 / (2 * Λ)) * X1 ^ 2 + 2 * Λ * Y1 ^ 2 - 2 * X1 * Y1 =
          (1 / (2 * Λ)) * (X1 - 2 * Λ * Y1) ^ 2 := by field_simp [hΛ_ne]; ring
      have hpos_div : 0 ≤ (1 / (2 * Λ)) * (X1 - 2 * Λ * Y1) ^ 2 := by positivity
      linarith
    have hY1_sq :
        2 * Λ * Y1 ^ 2 =
          C₁₁ * lam ^ 2 * β ^ 2 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
      dsimp only [Y1, C₁₁]
      have hr_pow2 : ((carlemanRadius x₀ x) ^ (-β - 1)) ^ 2 =
          (carlemanRadius x₀ x) ^ (-2 * β - 2) := by
        rw [← Real.rpow_natCast ((carlemanRadius x₀ x) ^ (-β - 1)) 2,
          ← Real.rpow_mul hr_pos.le]
        congr 1; norm_num; ring
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hr_pow2]
      ring
    linarith
  have hamgm_div :
      -u x * ellipticDivOp A u x ≤
        lam ^ 2 * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
          (4 / (lam * β)) * (carlemanRadius x₀ x) ^ (β + 2) * |ellipticDivOp A u x| ^ 2 := by
    have h1 : -u x * ellipticDivOp A u x ≤ |u x| * |ellipticDivOp A u x| := by
      have := le_abs_self (-u x * ellipticDivOp A u x)
      rwa [abs_mul, abs_neg] at this
    have h2 : 1 ≤ lam * (carlemanRadius x₀ x) ^ (-β) := by
      have hr_negβ : (carlemanRadius x₀ x) ^ (-β) = ((carlemanRadius x₀ x) ^ β)⁻¹ :=
        Real.rpow_neg hr_pos.le β
      rw [hr_negβ]
      have hpos_rβ : 0 < (carlemanRadius x₀ x) ^ β := Real.rpow_pos_of_pos hr_pos β
      rw [← div_eq_mul_inv, one_le_div hpos_rβ]
      linarith
    exact h1.trans (young_weighted_product hlam_pos hβ_pos hr_pos h2)
  have hW_pos : 0 < carlemanWeight lam β x₀ x := carlemanWeight_pos lam β x₀ x
  have hsym_u : ⟪gradient u x, A x (gradient u x)⟫_ℝ = ⟪A x (gradient u x), gradient u x⟫_ℝ :=
    (hA_symm (gradient u x) (gradient u x)).symm
  have h1 :
      (1 / (2 * Λ)) * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 -
        C₁₁ * lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 ≤
      carlemanWeight lam β x₀ x * ⟪gradient u x, A x (gradient u x)⟫_ℝ -
        2 * lam * β * (carlemanRadius x₀ x) ^ (-β - 2) * carlemanWeight lam β x₀ x *
          u x * ⟪x - x₀, A x (gradient u x)⟫_ℝ := by
    have hcrossW := mul_le_mul_of_nonneg_left hcross_U₁ hW_pos.le
    have hellW :
        carlemanWeight lam β x₀ x * (Λ⁻¹ * ‖gradient u x‖ ^ 2) ≤
          carlemanWeight lam β x₀ x * ⟪gradient u x, A x (gradient u x)⟫_ℝ := by
      rw [hsym_u]
      exact mul_le_mul_of_nonneg_left hA_ell hW_pos.le
    have hΛ_ne : Λ ≠ 0 := hΛ.ne'
    have hhalf :
        carlemanWeight lam β x₀ x * (Λ⁻¹ * ‖gradient u x‖ ^ 2) -
          carlemanWeight lam β x₀ x * ((1 / (2 * Λ)) * ‖gradient u x‖ ^ 2) =
        (1 / (2 * Λ)) * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 := by
      field_simp [hΛ_ne]; ring
    linarith
  have h2 :
      -lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 -
        4 * (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
          |ellipticDivOp A u x| ^ 2 / (lam * β) ≤
      carlemanWeight lam β x₀ x * u x * ellipticDivOp A u x := by
    have hamgmW := mul_le_mul_of_nonneg_left hamgm_div hW_pos.le
    have hβ_le_sq : β ≤ β ^ 2 := by nlinarith
    have hr_neg22 : 0 ≤ (carlemanRadius x₀ x) ^ (-2 * β - 2) :=
      (Real.rpow_pos_of_pos hr_pos (-2 * β - 2)).le
    have hβ_term :
        carlemanWeight lam β x₀ x *
          (lam ^ 2 * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) ≤
        lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
          (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by
      have hnonneg :
          0 ≤ carlemanWeight lam β x₀ x * lam ^ 2 *
            (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by positivity
      calc carlemanWeight lam β x₀ x *
            (lam ^ 2 * β * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2)
          = (carlemanWeight lam β x₀ x * lam ^ 2 *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) * β := by ring
        _ ≤ (carlemanWeight lam β x₀ x * lam ^ 2 *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) * β ^ 2 :=
            mul_le_mul_of_nonneg_left hβ_le_sq hnonneg
        _ = _ := by ring
    have hdiv_eq :
        carlemanWeight lam β x₀ x *
          ((4 / (lam * β)) * (carlemanRadius x₀ x) ^ (β + 2) * |ellipticDivOp A u x| ^ 2) =
        4 * (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
          |ellipticDivOp A u x| ^ 2 / (lam * β) := by ring
    linarith
  linarith

end CarlemanHelpers

/-! ### Pointwise Carleman Estimate -/

section MainTheorem

/-- Pointwise Carleman estimate and flux vector field bound for the divergence-form uniformly
elliptic operator $\mathrm{div}(A(\mathbf{x})\nabla u(\mathbf{x}))$ on the closure of a nonempty
bounded open set $\Omega \subseteq \mathbb{R}^d$ with observation point
$\mathbf{x}_0 \notin \overline{\Omega}$ and radial weight
$e^{2\lambda \|\mathbf{x} - \mathbf{x}_0\|^{-\beta}}$. -/
private lemma theorem_3_1_pointwise_carleman_global
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {Λ : ℝ} {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : EllipticMatrixField Ω Λ A) (hA_cd : ContDiff ℝ 2 A) :
    ∃ β₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ {β : ℝ}, β₀ ≤ β →
      ∀ {lam : ℝ}, 2 * (domainRMax Ω x₀) ^ β ≤ lam →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 2 u →
      ∃ U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ 1 U ∧
        (∀ x ∈ closure Ω,
          (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
            |ellipticDivOp A u x| ^ 2 ≥
          C₁ * (TauCeti.PDE.divVec U x +
            lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2)) ∧
        (∀ x ∈ closure Ω,
          ‖U x‖ ≤ C₂ * carlemanWeight lam β x₀ x *
            (lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
              lam * β * ‖gradient u x‖ ^ 2)) := by
  have hΛ : 0 < Λ := (ellipticMatrixField_iff.mp hA).1
  have hrmin_pos : 0 < domainRMin Ω x₀ := domainRMin_pos hΩ_bdd hΩ_ne hx₀
  let R := domainRMax Ω x₀
  have hR_pos : 0 < R := by
    obtain ⟨y₀, hy₀⟩ := hΩ_ne
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hΩ_open y₀ hy₀
    have hy₀_cl : y₀ ∈ closure Ω := subset_closure (hball (Metric.mem_ball_self hδ_pos))
    exact hrmin_pos.trans_le ((domainRMin_le x₀ hy₀_cl).trans (le_domainRMax hΩ_bdd x₀ hy₀_cl))
  obtain ⟨C_I1, hC_I1, hStep2⟩ := step2_estimate_I1 hΩ_bdd x₀ hA
  obtain ⟨β_s3, hβ_s3, C_P, hC_P, hStep3⟩ := step3_estimate_I2 hΩ_bdd hΩ_ne hx₀ hA hA_cd
  obtain ⟨MA_raw, hMA_raw⟩ :=
    hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hA_cd.continuous.continuousOn
  let MA := max MA_raw 1
  let C₆ : ℝ := (1 / 2 : ℝ) * Λ⁻¹ ^ 2
  let C₈ : ℝ := (1 / 2 : ℝ) * C₆
  let C₉ : ℝ := 2 * C_I1 + 1
  let C₁₁ : ℝ := 2 * Λ * MA ^ 2
  let β₀ : ℝ := max β_s3 (max (4 * C_I1 / C₆ + 1) (8 * Λ * C₉ * (C₁₁ + 1) / C₈ + 1))
  let m₀ : ℝ := min ((1 / 2 : ℝ) * C₈) C₉
  let C₁ : ℝ := m₀ / ((1 / 2 : ℝ) + 16 * Λ * C₉)
  let C₂ : ℝ := m₀⁻¹ * (4 * Λ * C₉ * MA * max (1 / 2 : ℝ) ((1 / 4 : ℝ) * R ^ 2) +
    6 * R * MA ^ 2 + C_P)
  refine ⟨β₀, by positivity, C₁, by positivity, C₂, by positivity,
    fun {β} hβ {lam} hlam {u} hu ↦ ?_⟩
  have hβ_s3_le : β_s3 ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : 2 ≤ β := hβ_s3.trans hβ_s3_le
  have hβ_pos : 0 < β := by linarith
  have hRβ_pos : 0 < R ^ β := Real.rpow_pos_of_pos hR_pos β
  have hlam_pos : 0 < lam := by linarith
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ carlemanHalfWeight lam β x₀ y * u y
  let V₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (2 * ⟪y - x₀, A y (gradient v y)⟫_ℝ) • (A y (gradient v y))
  let V₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ ⟪A y (gradient v y), gradient v y⟫_ℝ • (A y (y - x₀))
  let V₃ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (lam * β * (v y) ^ 2) • carlemanAuxP lam β x₀ A y
  let U₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (carlemanWeight lam β x₀ y * u y) • A y (gradient u y)
  let U_raw : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (m₀⁻¹ * lam * β) • ((-4 * Λ * C₉) • U₁ y + (V₁ y - V₂ y) + V₃ y)
  have hr3_pos : 0 < domainRMin Ω x₀ / 3 := by positivity
  let bump : ContDiffBump x₀ :=
    ⟨domainRMin Ω x₀ / 3, 2 * domainRMin Ω x₀ / 3, hr3_pos, by linarith⟩
  let U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (1 - bump y) • U_raw y
  have hv_cd_at : ∀ y ≠ x₀, ContDiffAt ℝ 2 v y := fun y hy ↦
    ((contDiffAt_carlemanHalfWeight lam β hy).of_le (by simp)).mul hu.contDiffAt
  have hU₁_cd : ∀ y ≠ x₀, ContDiffAt ℝ 1 U₁ y := fun y hy ↦ by
    have hW : ContDiffAt ℝ 1 (carlemanWeight lam β x₀) y :=
      (contDiffAt_carlemanWeight lam β hy).of_le (by norm_num)
    have hgu : ContDiffAt ℝ 1 (gradient u) y := hu.contDiffAt.gradient_right (by norm_num)
    exact (hW.mul (hu.contDiffAt.of_le (by norm_num))).smul
      ((hA_cd.contDiffAt.of_le (by norm_num)).clm_apply hgu)
  have hV12_cd : ∀ y ≠ x₀, ContDiffAt ℝ 1 (fun z ↦ V₁ z - V₂ z) y := fun y hy ↦ by
    have hvy := hv_cd_at y hy
    have hgv : ContDiffAt ℝ 1 (gradient v) y := hvy.gradient_right (by norm_num)
    have hAgv : ContDiffAt ℝ 1 (fun z ↦ A z (gradient v z)) y :=
      (hA_cd.contDiffAt.of_le (by norm_num)).clm_apply hgv
    have hsub : ContDiffAt ℝ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x₀) y :=
      (contDiffAt_id.sub contDiffAt_const).of_le le_top
    have hAsub : ContDiffAt ℝ 1 (fun z ↦ A z (z - x₀)) y :=
      (hA_cd.contDiffAt.of_le (by norm_num)).clm_apply hsub
    have hV₁ : ContDiffAt ℝ 1 V₁ y :=
      (contDiffAt_const.mul (hsub.inner ℝ hAgv)).smul hAgv
    have hV₂ : ContDiffAt ℝ 1 V₂ y := (hAgv.inner ℝ hgv).smul hAsub
    exact hV₁.sub hV₂
  have hV3_cd : ∀ y ≠ x₀, ContDiffAt ℝ 1 V₃ y := fun y hy ↦ by
    have hv1 : ContDiffAt ℝ 1 v y := (hv_cd_at y hy).of_le (by decide)
    exact (contDiffAt_const.mul (hv1.pow 2)).smul (contDiffAt_carlemanAuxP lam β hy hA_cd)
  have hU_raw_cd : ∀ y ≠ x₀, ContDiffAt ℝ 1 U_raw y := fun y hy ↦
    (((hU₁_cd y hy).const_smul (-4 * Λ * C₉)).add (hV12_cd y hy)).add (hV3_cd y hy)
      |>.const_smul (m₀⁻¹ * lam * β)
  have hU_cd : ContDiff ℝ 1 U := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.ball x₀ (domainRMin Ω x₀ / 3)
    · have hev : U =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
        have hb : bump z = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
        simp [U, hb]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hyne : y ≠ x₀ := by
        rintro rfl
        exact hy (Metric.mem_ball_self hr3_pos)
      have hbump_cd : ContDiffAt ℝ 1 bump y := (bump.contDiff (n := 1)).contDiffAt
      exact (contDiffAt_const.sub hbump_cd).smul (hU_raw_cd y hyne)
  have hU_eq_raw_nhds : ∀ x ∈ closure Ω, U =ᶠ[𝓝 x] U_raw := by
    intro x hx
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr3_pos)] with y hy
    have hx_dist : domainRMin Ω x₀ ≤ dist x x₀ := by
      simpa [dist_eq_norm, carlemanRadius_def] using domainRMin_le x₀ hx
    have hy_not_cb : y ∉ Metric.closedBall x₀ (2 * domainRMin Ω x₀ / 3) := by
      rw [Metric.mem_closedBall, not_le]
      have hyx : dist y x < domainRMin Ω x₀ / 3 := hy
      have htri : dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
      rw [dist_comm x y] at htri
      linarith
    have hnot_tsupp : y ∉ tsupport bump := by
      rw [bump.tsupport_eq]
      exact hy_not_cb
    have hbz : bump y = 0 := image_eq_zero_of_notMem_tsupport hnot_tsupp
    simp [U, hbz]
  refine ⟨U, hU_cd, ?_, ?_⟩
  · intro x hx
    have hxne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
    have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
    have hr_le_R : carlemanRadius x₀ x ≤ R := le_domainRMax hΩ_bdd x₀ hx
    have hrβ_le_half_lam : (carlemanRadius x₀ x) ^ β ≤ lam / 2 :=
      (Real.rpow_le_rpow hr_pos.le hr_le_R hβ_pos.le).trans (by linarith)
    have hMA_x : ‖A x‖ ≤ MA := (hMA_raw x hx).trans (le_max_left _ _)
    have hv_cl : ∀ y ∈ closure Ω, ContDiffAt ℝ 2 v y :=
      fun y hy ↦ hv_cd_at y (fun h ↦ hx₀ (h ▸ hy))
    have hβ_C8 : 4 * C_I1 ≤ C₆ * β := by
      have h1 : 4 * C_I1 / C₆ + 1 ≤ β :=
        (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
      have hC₆_ne : C₆ ≠ 0 := by positivity
      calc 4 * C_I1 = C₆ * (4 * C_I1 / C₆) := by field_simp [hC₆_ne]
        _ ≤ C₆ * β := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hStep4 :
        (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
            |ellipticDivOp A u x| ^ 2 / (2 * lam * β) ≥
          (divVec (fun y ↦ V₁ y - V₂ y) x + divVec V₃ x) +
            C₈ * lam ^ 2 * β ^ 3 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 -
            C₉ * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 :=
      step4_pointwise_bound hx hx₀ hA hC_I1 hlam_pos hβ_pos hβ_C8 hu
        (hStep2 hv_cl x hx) ((hStep3 hβ_s3_le hlam hv_cl x hx).1)
    have hStep5 :
        4 * (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
            |ellipticDivOp A u x| ^ 2 / (lam * β) ≥
          -divVec U₁ x -
            (C₁₁ + 1) * lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            (1 / (2 * Λ)) * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 :=
      step5_pointwise_bound hx hx₀ hA hA_cd hMA_x hlam_pos hβ2 hrβ_le_half_lam hu
    have hdiv_U :
        divVec U x =
          (m₀⁻¹ * lam * β) * ((-4 * Λ * C₉) * divVec U₁ x +
            (divVec (fun y ↦ V₁ y - V₂ y) x + divVec V₃ x)) := by
      rw [divVec_congr_nhds (hU_eq_raw_nhds x hx)]
      exact divVec_uraw_shape (m₀⁻¹ * lam * β) (-4 * Λ * C₉)
        ((hU₁_cd x hxne).differentiableAt one_ne_zero)
        ((hV12_cd x hxne).differentiableAt one_ne_zero)
        ((hV3_cd x hxne).differentiableAt one_ne_zero)
    have h4ΛC₉_pos : 0 < 4 * Λ * C₉ := by positivity
    have hStep5_scaled := mul_le_mul_of_nonneg_left hStep5 h4ΛC₉_pos.le
    have hΛ_ne : Λ ≠ 0 := hΛ.ne'
    have h4ΛC₉_cancel : (4 * Λ * C₉) * (1 / (2 * Λ)) = 2 * C₉ := by
      field_simp [hΛ_ne]; ring
    have hβ_C8' : 8 * Λ * C₉ * (C₁₁ + 1) ≤ C₈ * β := by
      have h1 : 8 * Λ * C₉ * (C₁₁ + 1) / C₈ + 1 ≤ β :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hβ)
      have hC₈_ne : C₈ ≠ 0 := by positivity
      calc 8 * Λ * C₉ * (C₁₁ + 1) = C₈ * (8 * Λ * C₉ * (C₁₁ + 1) / C₈) := by
            field_simp [hC₈_ne]
        _ ≤ C₈ * β := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hW_pos : 0 < carlemanWeight lam β x₀ x := carlemanWeight_pos lam β x₀ x
    have hr_neg22 : 0 ≤ (carlemanRadius x₀ x) ^ (-2 * β - 2) :=
      (Real.rpow_pos_of_pos hr_pos (-2 * β - 2)).le
    have hcomb_div :
        ((1 / 2 : ℝ) + 16 * Λ * C₉) * (carlemanRadius x₀ x) ^ (β + 2) *
            carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 / (lam * β) ≥
          ((-4 * Λ * C₉) * divVec U₁ x + (divVec (fun y ↦ V₁ y - V₂ y) x + divVec V₃ x)) +
            ((1 / 2 : ℝ) * C₈) * lam ^ 2 * β ^ 3 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            C₉ * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 := by
      have hnonneg_u :
          0 ≤ lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
            (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 := by positivity
      have hcoeff_u :
          ((1 / 2 : ℝ) * C₈) * lam ^ 2 * β ^ 3 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 ≤
            C₈ * lam ^ 2 * β ^ 3 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 -
            4 * Λ * C₉ * ((C₁₁ + 1) * lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) := by
        have hlin : ((1 / 2 : ℝ) * C₈) * β ≤ C₈ * β - 4 * Λ * C₉ * (C₁₁ + 1) := by linarith
        calc ((1 / 2 : ℝ) * C₈) * lam ^ 2 * β ^ 3 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2
            = (((1 / 2 : ℝ) * C₈) * β) * (lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
                (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) := by ring
          _ ≤ (C₈ * β - 4 * Λ * C₉ * (C₁₁ + 1)) * (lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
                (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) :=
              mul_le_mul_of_nonneg_right hlin hnonneg_u
          _ = _ := by ring
      have hgrad_part :
          (4 * Λ * C₉) * ((1 / (2 * Λ)) * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) =
            2 * C₉ * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 := by
        calc (4 * Λ * C₉) * ((1 / (2 * Λ)) * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2)
            = ((4 * Λ * C₉) * (1 / (2 * Λ))) *
                (carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) := by ring
          _ = (2 * C₉) * (carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) := by
              rw [h4ΛC₉_cancel]
          _ = _ := by ring
      have hStep5_exp :
          (-4 * Λ * C₉) * divVec U₁ x -
            4 * Λ * C₉ * ((C₁₁ + 1) * lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) +
            2 * C₉ * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2 ≤
          16 * Λ * C₉ * ((carlemanRadius x₀ x) ^ (β + 2) *
            carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 / (lam * β)) := by
        calc (-4 * Λ * C₉) * divVec U₁ x -
              4 * Λ * C₉ * ((C₁₁ + 1) * lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
                (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) +
              2 * C₉ * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2
            = 4 * Λ * C₉ * (-divVec U₁ x -
                (C₁₁ + 1) * lam ^ 2 * β ^ 2 * carlemanWeight lam β x₀ x *
                  (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
                (1 / (2 * Λ)) * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) := by
              rw [← hgrad_part]; ring
          _ ≤ 4 * Λ * C₉ * (4 * (carlemanRadius x₀ x) ^ (β + 2) *
                carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 / (lam * β)) :=
              hStep5_scaled
          _ = 16 * Λ * C₉ * ((carlemanRadius x₀ x) ^ (β + 2) *
                carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 / (lam * β)) := by ring
      have hlhs_split :
          ((1 / 2 : ℝ) + 16 * Λ * C₉) * (carlemanRadius x₀ x) ^ (β + 2) *
              carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 / (lam * β) =
            (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
              |ellipticDivOp A u x| ^ 2 / (2 * lam * β) +
            16 * Λ * C₉ * ((carlemanRadius x₀ x) ^ (β + 2) *
              carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 / (lam * β)) := by ring
      linarith
    have hm₀_pos : 0 < m₀ := by positivity
    have hm₀_ne : m₀ ≠ 0 := hm₀_pos.ne'
    have hlb_pos : 0 < lam * β := by positivity
    have hmul_lb := mul_le_mul_of_nonneg_left hcomb_div hlb_pos.le
    have hlb_ne : lam * β ≠ 0 := hlb_pos.ne'
    have hlhs_simp :
        (lam * β) * (((1 / 2 : ℝ) + 16 * Λ * C₉) * (carlemanRadius x₀ x) ^ (β + 2) *
          carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2 / (lam * β)) =
        ((1 / 2 : ℝ) + 16 * Λ * C₉) * ((carlemanRadius x₀ x) ^ (β + 2) *
          carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2) := by
      field_simp [hlb_ne]
    have hrhs_simp :
        (lam * β) * (((-4 * Λ * C₉) * divVec U₁ x +
            (divVec (fun y ↦ V₁ y - V₂ y) x + divVec V₃ x)) +
          ((1 / 2 : ℝ) * C₈) * lam ^ 2 * β ^ 3 * carlemanWeight lam β x₀ x *
            (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
          C₉ * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) =
        m₀ * divVec U x +
          ((1 / 2 : ℝ) * C₈) * (lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
            (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) +
          C₉ * (lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) := by
      rw [hdiv_U]
      calc (lam * β) * (((-4 * Λ * C₉) * divVec U₁ x +
              (divVec (fun y ↦ V₁ y - V₂ y) x + divVec V₃ x)) +
            ((1 / 2 : ℝ) * C₈) * lam ^ 2 * β ^ 3 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            C₉ * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2)
          = (m₀ * m₀⁻¹) * ((lam * β) * ((-4 * Λ * C₉) * divVec U₁ x +
              (divVec (fun y ↦ V₁ y - V₂ y) x + divVec V₃ x))) +
            ((1 / 2 : ℝ) * C₈) * (lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) +
            C₉ * (lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) := by
            rw [mul_inv_cancel₀ hm₀_ne]; ring
        _ = _ := by ring
    have hm1 : m₀ ≤ (1 / 2 : ℝ) * C₈ := min_le_left _ _
    have hm2 : m₀ ≤ C₉ := min_le_right _ _
    have ht1 :
        m₀ * (lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) ≤
          ((1 / 2 : ℝ) * C₈) * (lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) :=
      mul_le_mul_of_nonneg_right hm1 (by positivity)
    have ht2 :
        m₀ * (lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) ≤
          C₉ * (lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hm2 (by positivity)
    have hm₀_dist :
        m₀ * (divVec U x +
            lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) =
          m₀ * divVec U x +
            m₀ * (lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2) +
            m₀ * (lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) := by ring
    have hmin_le :
        m₀ * (divVec U x +
              lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
                (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
              lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2) ≤
          ((1 / 2 : ℝ) + 16 * Λ * C₉) * ((carlemanRadius x₀ x) ^ (β + 2) *
            carlemanWeight lam β x₀ x * |ellipticDivOp A u x| ^ 2) := by
      linarith
    have hden_pos : 0 < (1 / 2 : ℝ) + 16 * Λ * C₉ := by positivity
    rw [ge_iff_le]
    dsimp only [C₁]
    rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos,
      mul_comm _ ((1 / 2 : ℝ) + 16 * Λ * C₉)]
    exact hmin_le
  · intro x hx
    have hxne : x ≠ x₀ := fun h ↦ hx₀ (h ▸ hx)
    have hr_pos : 0 < carlemanRadius x₀ x := carlemanRadius_pos hxne
    have hr_le_R : carlemanRadius x₀ x ≤ R := le_domainRMax hΩ_bdd x₀ hx
    have hrβ_le_half_lam : (carlemanRadius x₀ x) ^ β ≤ lam / 2 :=
      (Real.rpow_le_rpow hr_pos.le hr_le_R hβ_pos.le).trans (by linarith)
    have hMA_x : ‖A x‖ ≤ MA := (hMA_raw x hx).trans (le_max_left _ _)
    have hP_le := (hStep3 hβ_s3_le hlam (fun y hy ↦ hv_cd_at y (fun h ↦ hx₀ (h ▸ hy))) x hx).2
    rw [(hU_eq_raw_nhds x hx).eq_of_nhds]
    exact pointwise_carleman_flux_bound hΩ_bdd hx hx₀ hΛ hMA_x
      (by positivity) hC_P (by positivity) hlam_pos hβ2 hrβ_le_half_lam
      (hu.differentiable (by decide) x) hP_le

/-- Pointwise Carleman estimate and flux vector field bound for the divergence-form uniformly
elliptic operator $\mathrm{div}(A(\mathbf{x})\nabla u(\mathbf{x}))$ on the closure of a nonempty
bounded open set $\Omega \subseteq \mathbb{R}^d$ with observation point
$\mathbf{x}_0 \notin \overline{\Omega}$ and radial weight
$e^{2\lambda \|\mathbf{x} - \mathbf{x}_0\|^{-\beta}}$, assuming $C^2$ regularity of $A$ and $u$
on $\overline{\Omega}$. -/
theorem theorem_3_1_pointwise_carleman {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∉ closure Ω)
    {Λ : ℝ} {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : EllipticMatrixField Ω Λ A) :
    ∃ β₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ {β : ℝ}, β₀ ≤ β →
      ∀ {lam : ℝ}, 2 * (domainRMax Ω x₀) ^ β ≤ lam →
      ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, (∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) →
      ∃ U : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ 1 U ∧
        (∀ x ∈ closure Ω,
          (carlemanRadius x₀ x) ^ (β + 2) * carlemanWeight lam β x₀ x *
            |ellipticDivOp A u x| ^ 2 ≥
          C₁ * (TauCeti.PDE.divVec U x +
            lam ^ 3 * β ^ 4 * carlemanWeight lam β x₀ x *
              (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
            lam * β * carlemanWeight lam β x₀ x * ‖gradient u x‖ ^ 2)) ∧
        (∀ x ∈ closure Ω,
          ‖U x‖ ≤ C₂ * carlemanWeight lam β x₀ x *
            (lam ^ 3 * β ^ 3 * (carlemanRadius x₀ x) ^ (-2 * β - 2) * |u x| ^ 2 +
              lam * β * ‖gradient u x‖ ^ 2)) := by
  obtain ⟨A_ext, hA_ext_cd, hA_ext_nhds⟩ :=
    exists_global_contDiff_of_contDiffAt_closure hΩ_bdd (ellipticMatrixField_iff.mp hA).2.1
  have hA_ext : EllipticMatrixField Ω Λ A_ext := by
    rw [ellipticMatrixField_iff]
    refine ⟨(ellipticMatrixField_iff.mp hA).1, fun x _ ↦ hA_ext_cd.contDiffAt, ?_, ?_⟩
    · intro x hx ξ η
      rw [(hA_ext_nhds x hx).eq_of_nhds]
      exact (ellipticMatrixField_iff.mp hA).2.2.1 x hx ξ η
    · intro x hx ξ
      rw [(hA_ext_nhds x hx).eq_of_nhds]
      exact (ellipticMatrixField_iff.mp hA).2.2.2 x hx ξ
  obtain ⟨β₀, hβ₀, C₁, hC₁, C₂, hC₂, hglobal⟩ :=
    theorem_3_1_pointwise_carleman_global hΩ_open hΩ_bdd hΩ_ne hx₀ hA_ext hA_ext_cd
  refine ⟨β₀, hβ₀, C₁, hC₁, C₂, hC₂, fun {β} hβ {lam} hlam {u} hu ↦ ?_⟩
  obtain ⟨u_ext, hu_ext_cd, hu_ext_nhds⟩ :=
    exists_global_contDiff_of_contDiffAt_closure hΩ_bdd hu
  obtain ⟨U, hU_cd, hpt, hfl⟩ := hglobal hβ hlam hu_ext_cd
  refine ⟨U, hU_cd, ?_, ?_⟩
  · intro x hx
    have h := hpt x hx
    have hu_x : u_ext x = u x := (hu_ext_nhds x hx).eq_of_nhds
    have hgu_x : gradient u_ext x = gradient u x :=
      gradient_eq_of_eventuallyEq (hu_ext_nhds x hx)
    have hdiv_x : ellipticDivOp A_ext u_ext x = ellipticDivOp A u x := by
      rw [ellipticDivOp_apply, ellipticDivOp_apply]
      refine divVec_congr_nhds ?_
      have hu_nhds_grad : ∀ᶠ y in 𝓝 x, gradient u_ext y = gradient u y := by
        obtain ⟨s, hs_eq, hs_open, hx_s⟩ := _root_.eventually_nhds_iff.mp (hu_ext_nhds x hx)
        filter_upwards [hs_open.mem_nhds hx_s] with y hy
        exact gradient_eq_of_eventuallyEq
          (Filter.eventually_of_mem (hs_open.mem_nhds hy) hs_eq)
      exact (Filter.Eventually.and (hA_ext_nhds x hx) hu_nhds_grad).mono fun y ⟨hAy, hgy⟩ ↦ by
        dsimp only
        rw [hAy, hgy]
    rwa [hu_x, hgu_x, hdiv_x] at h
  · intro x hx
    have h := hfl x hx
    have hu_x : u_ext x = u x := (hu_ext_nhds x hx).eq_of_nhds
    have hgu_x : gradient u_ext x = gradient u x :=
      gradient_eq_of_eventuallyEq (hu_ext_nhds x hx)
    rwa [hu_x, hgu_x] at h

end MainTheorem

end Papers.arxiv_2206_09824
