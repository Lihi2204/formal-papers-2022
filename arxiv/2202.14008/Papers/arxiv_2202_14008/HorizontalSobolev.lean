module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Pinamonti, Simone Verzellesi, and Changyou Wang, "The Aronsson Equation for Absolute
Minimizers of Supremal Functionals in Carnot-Carathéodory Spaces", arXiv:2202.14008,
https://arxiv.org/abs/2202.14008 (DOI: https://doi.org/10.1112/blms.12773). Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Convolution.HolderMollifier
public import Papers.arxiv_2202_14008.CarnotDefs

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Horizontal Sobolev Calculus, Radial Mollification, and Friedrichs Commutator

Integration by parts, uniqueness for distributional `X`-gradients, radial mollification, and
the uniform Friedrichs commutator estimate `\eqref{stimadelta}` on Carnot–Carathéodory spaces
(`arXiv:2202.14008`, Sections 1 and 2.3).

## Main declarations

- **Integration by parts, classical-to-weak `X`-gradient, and uniqueness**:
  - `integral_horizDiv_eq_zero`: vanishing integral of `horizDiv X φ` on `U`.
  - `hasWeakXGradOn_of_contDiffOn`, `memWX1p_of_contDiffOn_of_compactlyContained`,
    `isC1XOn_of_contDiffOn`: classical `C¹` functions lie in `C¹_X` and `W^{1,∞}_X(V)`.
  - `hasWeakXGradOn_unique_ae`, `canonicalXGrad`: a.e. uniqueness and canonical
    representative of the weak horizontal gradient.
- **Radial mollification and Friedrichs commutator**:
  - `mollifyScalar`, `mollifyVec`: Haar-rescaled radial mollification of
    functions restricted to `W`.
  - `contDiff_mollifyScalar`, `tendstoUniformlyOn_mollifyScalar`,
    `mollifyVec_eq_integral_ball`.
  - `exists_friedrichs_commutator_modulus`: uniform commutator bound `\eqref{stimadelta}`
    on compactly contained open sets `V ⋐ W ⋐ U`.

## Source correspondence

- Section 1 (lines 152–160): distributional `X`-gradient, `W^{1,p}_X(U)`, and `W^{1,p}_{X,loc}(U)`.
- Section 2.3 (lines 537–546, `\eqref{stimadelta}`): uniform Friedrichs commutator estimate for
  radial mollifications.
-/

@[expose] public section

open scoped ENNReal NNReal InnerProductSpace Topology ContDiff
open MeasureTheory Set Filter

namespace Papers.arxiv_2202_14008

variable {m n : ℕ}

/-! ### 1. Radial mollification on subdomains and basic identities -/

section MollifyDefs

variable (W : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)

/-- Radial mollification of `u : ℝⁿ → ℝ` restricted to `W`, using `normalizedRadialBump` at scale
`δ`. -/
noncomputable def mollifyScalar (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  radialMollification normalizedRadialBump δ (W.indicator u) x

lemma mollifyScalar_def (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    mollifyScalar W δ u = radialMollification normalizedRadialBump δ (W.indicator u) := rfl

@[simp, grind =]
lemma mollifyScalar_apply (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    mollifyScalar W δ u x = radialMollification normalizedRadialBump δ (W.indicator u) x := rfl

/-- Coordinatewise radial mollification of `g : ℝⁿ → ℝᵐ` restricted to `W`. -/
noncomputable def mollifyVec (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ mollifyScalar W δ (fun y ↦ g y j) x

lemma mollifyVec_def (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    mollifyVec W δ g = fun x ↦ WithLp.toLp 2 fun j ↦ mollifyScalar W δ (fun y ↦ g y j) x := rfl

@[simp, grind =]
lemma mollifyVec_apply (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    mollifyVec W δ g x j = mollifyScalar W δ (fun y ↦ g y j) x := rfl

end MollifyDefs

/-! ### 2. Integration by parts, classical-to-weak gradient, uniqueness, and mollifier properties -/

section WeakCalculus

variable {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {U V W : Set (EuclideanSpace ℝ (Fin n))}

private lemma notMem_tsupport_coord_contraction
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ tsupport φ) (i : Fin n) :
    x ∉ tsupport (fun y ↦ ∑ j : Fin m, φ y j * X j y i) := fun hm ↦
  hx (closure_mono (fun y hy ↦ by
    rw [Function.mem_support] at hy ⊢; intro h0; apply hy; simp [h0]) hm)

private lemma setIntegral_fderiv_coord_eq_zero {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_cd : ContDiff ℝ 1 F) (hF_cs : HasCompactSupport F) (hF_sub : tsupport F ⊆ U)
    (i : Fin n) :
    ∫ x in U, fderiv ℝ F x (EuclideanSpace.single i 1) = 0 := by
  have hF_not : ∀ y ∉ U, fderiv ℝ F y (EuclideanSpace.single i 1) = 0 := fun y hy ↦ by
    rw [fderiv_of_notMem_tsupport ℝ fun hm ↦ hy (hF_sub hm), zero_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF_not]
  have hint : Integrable (fderiv ℝ F) volume :=
    (hF_cd.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hF_cs.fderiv ℝ)
  rw [← ContinuousLinearMap.integral_apply hint (EuclideanSpace.single i 1),
    hF_cs.integral_fderiv_eq_zero hF_cd, zero_apply]

private lemma integrableOn_of_eq_zero_outside {K : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfK : IntegrableOn f K volume) (hzero : ∀ x ∈ U \ K, f x = 0) :
    IntegrableOn f U volume := by
  have hmeas : MeasurableSet (U \ K) := hU.measurableSet.diff hK.measurableSet
  rw [← union_sdiff_cancel hKU]
  exact hfK.union <|
    IntegrableOn.congr_fun (integrable_zero _ _ _) (fun x hx ↦ (hzero x hx).symm) hmeas

private lemma contDiffOn_coord_X (hX : ∀ j, ContDiffOn ℝ 1 (X j) U) (j : Fin m) (i : Fin n) :
    ContDiffOn ℝ 1 (fun y ↦ X j y i) U := by
  change ContDiffOn ℝ 1 (fun y ↦ (EuclideanSpace.proj i) (X j y)) U
  exact (EuclideanSpace.proj i).contDiff.comp_contDiffOn (hX j)

private lemma contDiff_coord_test {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (j : Fin m) : ContDiff ℝ 1 (fun y ↦ φ y j) := by
  change ContDiff ℝ 1 (fun y ↦ (EuclideanSpace.proj j) (φ y))
  exact (EuclideanSpace.proj j).contDiff.comp (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞)))

private lemma continuousOn_classicalXGrad (hU : IsOpen U)
    (hX : ∀ j, ContDiffOn ℝ 1 (X j) U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 1 u U) : ContinuousOn (classicalXGrad X u) U := by
  have hf_u : ContinuousOn (fderiv ℝ u) U :=
    (hu.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun y hy ↦
      (fderivWithin_of_isOpen hU hy).symm
  have hpi : ContinuousOn (fun x j ↦ fderiv ℝ u x (X j x)) U :=
    continuousOn_pi.mpr fun j ↦ hf_u.clm_apply (hX j).continuousOn
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousOn.comp hpi (mapsTo_univ _ _)

/-- The integral of `horizDiv X φ` over `U` vanishes for every `φ ∈ C^∞_c(U, ℝᵐ)` when
`X_j ∈ C¹(U)`. -/
theorem integral_horizDiv_eq_zero (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcomp : HasCompactSupport φ) (hsupp : tsupport φ ⊆ U) :
    ∫ x in U, horizDiv X φ x = 0 := by
  obtain ⟨ψ, hψ, -, hψ1, -, hψU⟩ := hcomp.isCompact.exists_contDiff_cutoff hU hsupp
  have hXi := contDiffOn_coord_X hX
  have hterm : ∀ i : Fin n, ∫ x in U, fderiv ℝ (fun y ↦ ∑ j : Fin m, φ y j * X j y i) x
      (EuclideanSpace.single i 1) = 0 := fun i ↦ by
    let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∑ j : Fin m, φ y j * (ψ y • X j y i)
    have hF_cd : ContDiff ℝ 1 F := ContDiff.sum fun j _ ↦
      (contDiff_coord_test hφ j).mul
        ((hXi j i).contDiff_smul_of_tsupport_subset hU (hψ.of_le (by simp)).contDiffOn hψU)
    have hF_cs : HasCompactSupport F := hcomp.mono fun y hy ↦ by
      rw [Function.mem_support] at hy ⊢; intro h0; apply hy
      exact Finset.sum_eq_zero fun j _ ↦ by simp [h0]
    have hF_sub : tsupport F ⊆ U := (closure_mono fun y hy ↦ by
      rw [Function.mem_support] at hy ⊢; intro h0; apply hy; simp [F, h0]).trans hsupp
    have hF_eq : EqOn (fun y ↦ fderiv ℝ (fun z ↦ ∑ j : Fin m, φ z j * X j z i) y
        (EuclideanSpace.single i 1)) (fun y ↦ fderiv ℝ F y (EuclideanSpace.single i 1)) U := by
      intro y _
      by_cases hyφ : y ∈ tsupport φ
      · have hder : fderiv ℝ (fun z ↦ ∑ j : Fin m, φ z j * X j z i) y = fderiv ℝ F y := by
          refine Filter.EventuallyEq.fderiv_eq ?_
          filter_upwards [isOpen_interior.mem_nhds (hψ1 hyφ)] with z hz
          simp [F, show ψ z = 1 from interior_subset hz]
        dsimp only; rw [hder]
      · have hnotF : y ∉ tsupport F := fun hm ↦ hyφ (closure_mono (fun z hz ↦ by
          rw [Function.mem_support] at hz ⊢; intro h0; apply hz; simp [F, h0]) hm)
        dsimp only
        rw [fderiv_of_notMem_tsupport ℝ (notMem_tsupport_coord_contraction hyφ i),
          fderiv_of_notMem_tsupport ℝ hnotF]
    rw [setIntegral_congr_fun hU.measurableSet hF_eq]
    exact setIntegral_fderiv_coord_eq_zero hF_cd hF_cs hF_sub i
  have hint_i : ∀ i : Fin n, IntegrableOn
      (fun x ↦ fderiv ℝ (fun y ↦ ∑ j : Fin m, φ y j * X j y i) x (EuclideanSpace.single i 1))
      U volume := fun i ↦ by
    have hcd : ContDiffOn ℝ 1 (fun y ↦ ∑ j : Fin m, φ y j * X j y i) U :=
      ContDiffOn.sum fun j _ ↦
        (contDiff_coord_test hφ j).contDiffOn.mul (hXi j i)
    have hcf : ContinuousOn (fderiv ℝ (fun y ↦ ∑ j : Fin m, φ y j * X j y i)) U :=
      (hcd.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun y hy ↦
        (fderivWithin_of_isOpen hU hy).symm
    have hcont : ContinuousOn
        (fun y ↦ fderiv ℝ (fun z ↦ ∑ j : Fin m, φ z j * X j z i) y (EuclideanSpace.single i 1))
        (tsupport φ) :=
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i 1)).continuous.comp_continuousOn hcf).mono hsupp
    exact integrableOn_of_eq_zero_outside hU (isClosed_tsupport φ) hsupp
      (hcont.integrableOn_compact hcomp.isCompact) fun y hy ↦ by
        simp [fderiv_of_notMem_tsupport ℝ (notMem_tsupport_coord_contraction hy.2 i)]
  simp_rw [horizDiv_def]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_i i)]
  exact Finset.sum_eq_zero fun i _ ↦ hterm i

/-- Every `C¹(U)` function has weak `X`-gradient `classicalXGrad X u` when `X_j ∈ C¹(U)`. -/
theorem hasWeakXGradOn_of_contDiffOn (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 1 u U) :
    HasWeakXGradOn X U u (classicalXGrad X u) := by
  have hXi := contDiffOn_coord_X hX
  have hg_cont := continuousOn_classicalXGrad hU hX hu
  refine ⟨hu.continuousOn.locallyIntegrableOn hU.measurableSet,
    hg_cont.locallyIntegrableOn hU.measurableSet, fun φ hφ hcomp hsupp ↦ ?_⟩
  obtain ⟨ψ, hψ, -, hψ1, -, hψU⟩ := hcomp.isCompact.exists_contDiff_cutoff hU hsupp
  have hprod_eq : ∀ x ∈ U, ⟪classicalXGrad X u x, φ x⟫_ℝ + u x * horizDiv X φ x =
      ∑ i : Fin n, fderiv ℝ (fun y ↦ u y * ∑ j : Fin m, φ y j * X j y i) x
        (EuclideanSpace.single i 1) := fun x hx ↦ by
    have hux : DifferentiableAt ℝ u x :=
      (hu.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
    have hVx : ∀ i : Fin n, DifferentiableAt ℝ (fun y ↦ ∑ j : Fin m, φ y j * X j y i) x :=
      fun i ↦ DifferentiableAt.fun_sum fun j _ ↦
        ((contDiff_coord_test (hφ.of_le (by simp)) j).differentiable one_ne_zero x).mul
          (((hXi j i).differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx))
    have hsum_fderiv : ∑ i : Fin n, fderiv ℝ (fun y ↦ u y * ∑ j : Fin m, φ y j * X j y i) x
        (EuclideanSpace.single i 1) =
        ∑ i : Fin n, (u x * fderiv ℝ (fun y ↦ ∑ j : Fin m, φ y j * X j y i) x
            (EuclideanSpace.single i 1) +
          (∑ j : Fin m, φ x j * X j x i) * fderiv ℝ u x (EuclideanSpace.single i 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfm : fderiv ℝ (fun y ↦ u y * ∑ j : Fin m, φ y j * X j y i) x =
          u x • fderiv ℝ (fun y ↦ ∑ j : Fin m, φ y j * X j y i) x +
          (∑ j : Fin m, φ x j * X j x i) • fderiv ℝ u x := fderiv_fun_mul hux (hVx i)
      rw [hfm, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hsum_fderiv, Finset.sum_add_distrib, ← Finset.mul_sum, horizDiv_def, add_comm]
    congr 1
    rw [classicalXGrad_inner_eq_fderiv]
    have hdecomp : ∑ j : Fin m, φ x j • X j x =
        ∑ i : Fin n, (∑ j : Fin m, φ x j * X j x i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    rw [hdecomp, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hterm : ∀ i : Fin n, ∫ x in U, fderiv ℝ (fun y ↦ u y * ∑ j : Fin m, φ y j * X j y i) x
      (EuclideanSpace.single i 1) = 0 := fun i ↦ by
    let F : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ (ψ y • u y) * ∑ j : Fin m, φ y j * (ψ y • X j y i)
    have hF_cd : ContDiff ℝ 1 F :=
      (hu.contDiff_smul_of_tsupport_subset hU (hψ.of_le (by simp)).contDiffOn hψU).mul
        (ContDiff.sum fun j _ ↦ (contDiff_coord_test (hφ.of_le (by simp)) j).mul
          ((hXi j i).contDiff_smul_of_tsupport_subset hU (hψ.of_le (by simp)).contDiffOn hψU))
    have hF_cs : HasCompactSupport F := hcomp.mono fun y hy ↦ by
      rw [Function.mem_support] at hy ⊢; intro h0; apply hy
      dsimp only [F]
      rw [Finset.sum_eq_zero (fun j _ ↦ by simp [h0]), mul_zero]
    have hF_sub : tsupport F ⊆ U := (closure_mono fun y hy ↦ by
      rw [Function.mem_support] at hy ⊢; intro h0; apply hy; simp [F, h0]).trans hsupp
    have hF_eq : EqOn (fun y ↦ fderiv ℝ (fun z ↦ u z * ∑ j : Fin m, φ z j * X j z i) y
        (EuclideanSpace.single i 1)) (fun y ↦ fderiv ℝ F y (EuclideanSpace.single i 1)) U := by
      intro y _
      by_cases hyφ : y ∈ tsupport φ
      · have hder : fderiv ℝ (fun z ↦ u z * ∑ j : Fin m, φ z j * X j z i) y = fderiv ℝ F y := by
          refine Filter.EventuallyEq.fderiv_eq ?_
          filter_upwards [isOpen_interior.mem_nhds (hψ1 hyφ)] with z hz
          simp [F, show ψ z = 1 from interior_subset hz]
        dsimp only; rw [hder]
      · have hnot1 : y ∉ tsupport (fun z ↦ u z * ∑ j : Fin m, φ z j * X j z i) := fun hm ↦
          hyφ (closure_mono (fun z hz ↦ by
            rw [Function.mem_support] at hz ⊢; intro h0; apply hz; simp [h0]) hm)
        have hnot2 : y ∉ tsupport F := fun hm ↦
          hyφ (closure_mono (fun z hz ↦ by
            rw [Function.mem_support] at hz ⊢; intro h0; apply hz; simp [F, h0]) hm)
        dsimp only; rw [fderiv_of_notMem_tsupport ℝ hnot1, fderiv_of_notMem_tsupport ℝ hnot2]
    rw [setIntegral_congr_fun hU.measurableSet hF_eq]
    exact setIntegral_fderiv_coord_eq_zero hF_cd hF_cs hF_sub i
  have hint_prod : ∀ i : Fin n, IntegrableOn
      (fun y ↦ fderiv ℝ (fun z ↦ u z * ∑ j : Fin m, φ z j * X j z i) y
        (EuclideanSpace.single i 1)) U volume := fun i ↦ by
    have hcd : ContDiffOn ℝ 1 (fun y ↦ u y * ∑ j : Fin m, φ y j * X j y i) U :=
      hu.mul (ContDiffOn.sum fun j _ ↦
        (contDiff_coord_test (hφ.of_le (by simp)) j).contDiffOn.mul (hXi j i))
    have hcf : ContinuousOn (fderiv ℝ (fun y ↦ u y * ∑ j : Fin m, φ y j * X j y i)) U :=
      (hcd.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun y hy ↦
        (fderivWithin_of_isOpen hU hy).symm
    have hcont : ContinuousOn
        (fun y ↦ fderiv ℝ (fun z ↦ u z * ∑ j : Fin m, φ z j * X j z i) y
          (EuclideanSpace.single i 1)) (tsupport φ) :=
      ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i 1)).continuous.comp_continuousOn hcf).mono hsupp
    exact integrableOn_of_eq_zero_outside hU (isClosed_tsupport φ) hsupp
      (hcont.integrableOn_compact hcomp.isCompact) fun y hy ↦ by
        have hnot : y ∉ tsupport (fun z ↦ u z * ∑ j : Fin m, φ z j * X j z i) := fun hm ↦
          hy.2 (closure_mono (fun z hz ↦ by
            rw [Function.mem_support] at hz ⊢; intro h0; apply hz; simp [h0]) hm)
        simp [fderiv_of_notMem_tsupport ℝ hnot]
  have hint_L : IntegrableOn (fun x ↦ ⟪classicalXGrad X u x, φ x⟫_ℝ) U volume :=
    integrableOn_of_eq_zero_outside hU (isClosed_tsupport φ) hsupp
      (((hg_cont.mono hsupp).inner hφ.continuous.continuousOn).integrableOn_compact
        hcomp.isCompact) fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy.2]
  have hint_R : IntegrableOn (fun x ↦ u x * horizDiv X φ x) U volume := by
    have hterm_cont : ∀ i : Fin n, ContinuousOn
        (fun y ↦ fderiv ℝ (fun z ↦ ∑ j : Fin m, φ z j * X j z i) y (EuclideanSpace.single i 1))
        (tsupport φ) := fun i ↦ by
      have hcd : ContDiffOn ℝ 1 (fun y ↦ ∑ j : Fin m, φ y j * X j y i) U :=
        ContDiffOn.sum fun j _ ↦
          (contDiff_coord_test (hφ.of_le (by simp)) j).contDiffOn.mul (hXi j i)
      have hcf : ContinuousOn (fderiv ℝ (fun y ↦ ∑ j : Fin m, φ y j * X j y i)) U :=
        (hcd.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun y hy ↦
          (fderivWithin_of_isOpen hU hy).symm
      exact ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single i 1)).continuous.comp_continuousOn hcf).mono hsupp
    have hdiv_cont : ContinuousOn (horizDiv X φ) (tsupport φ) := by
      change ContinuousOn (fun y ↦ ∑ i : Fin n,
        fderiv ℝ (fun z ↦ ∑ j : Fin m, φ z j * X j z i) y (EuclideanSpace.single i 1)) (tsupport φ)
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp [continuousOn_const])
        fun i s hi hs ↦ by simp_rw [Finset.sum_insert hi]; exact (hterm_cont i).add hs
    exact integrableOn_of_eq_zero_outside hU (isClosed_tsupport φ) hsupp
      (((hu.continuousOn.mono hsupp).mul hdiv_cont).integrableOn_compact hcomp.isCompact)
      fun y hy ↦ by simp [horizDiv_eq_zero_of_notMem_tsupport X hy.2]
  have hsum0 : ∫ x in U, (⟪classicalXGrad X u x, φ x⟫_ℝ + u x * horizDiv X φ x) = 0 := by
    rw [setIntegral_congr_fun hU.measurableSet hprod_eq,
      integral_finsetSum Finset.univ (fun i _ ↦ hint_prod i)]
    exact Finset.sum_eq_zero fun i _ ↦ hterm i
  rw [integral_add hint_L hint_R] at hsum0
  linarith

/-- Every `C¹(U)` function belongs to `C¹_X(U)` when `X_j ∈ C¹(U)`. -/
theorem isC1XOn_of_contDiffOn (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 1 u U) : IsC1XOn X U u :=
  ⟨hu.continuousOn, classicalXGrad X u, continuousOn_classicalXGrad hU hX hu,
    hasWeakXGradOn_of_contDiffOn hU hX hu⟩

/-- Every `C¹(U)` function belongs to `W^{1,p}_X(V)` for any `V ⋐ U` and `p : ℝ≥0∞` when
`X_j ∈ C¹(U)`. -/
theorem memWX1p_of_contDiffOn_of_compactlyContained (hU : IsOpen U)
    (hX : ∀ j, ContDiffOn ℝ 1 (X j) U) (hVU : CompactlyContained V U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 1 u U) (p : ℝ≥0∞) :
    MemWX1p X V p u := by
  have htop : MemWX1p X V ⊤ u := (isC1XOn_of_contDiffOn hU hX hu).memWX1pLoc_top V hVU
  obtain ⟨hu_top, g, hwg, hg_top⟩ := htop
  have hfin : volume V < ⊤ := hVU.isBounded.measure_lt_top
  have : IsFiniteMeasure (volume.restrict V) := ⟨by simpa using hfin⟩
  exact ⟨hu_top.mono_exponent le_top, g, hwg, hg_top.mono_exponent le_top⟩

/-- A.e. uniqueness of the weak horizontal gradient on an open set `U`. -/
theorem hasWeakXGradOn_unique_ae (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h₁ : HasWeakXGradOn X U u g₁) (h₂ : HasWeakXGradOn X U u g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  have hcoord : ∀ j : Fin m, ∀ᵐ x ∂volume, x ∈ U → g₁ x j - g₂ x j = 0 := fun j ↦ by
    have hloc : LocallyIntegrableOn (fun x ↦ g₁ x j - g₂ x j) U volume := fun x hx ↦ by
      obtain ⟨s₁, hs₁, hi₁⟩ := h₁.2.1 x hx
      obtain ⟨s₂, hs₂, hi₂⟩ := h₂.2.1 x hx
      refine ⟨s₁ ∩ s₂, inter_mem hs₁ hs₂, ?_⟩
      exact ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integrable_comp
        (hi₁.mono_set inter_subset_left)).sub
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integrable_comp
        (hi₂.mono_set inter_subset_right))
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hcomp hsupp ↦ ?_
    let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
      fun x ↦ φ x • EuclideanSpace.single j (1 : ℝ)
    have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ := (hφ.of_le (by simp)).smul contDiff_const
    have hΦ_cs : HasCompactSupport Φ := hcomp.smul_right
    have hΦ_supp : tsupport Φ ⊆ U := (tsupport_smul_subset_left φ _).trans hsupp
    have hi : ∀ {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)},
        LocallyIntegrableOn g U volume → IntegrableOn (fun x ↦ ⟪g x, Φ x⟫_ℝ) U volume := by
      intro g hg
      have hintK := hg.integrableOn_compact_subset hΦ_supp hΦ_cs.isCompact
      obtain ⟨M, hM⟩ := hΦ_cs.exists_bound_of_continuous hΦ_cd.continuous
      refine integrableOn_of_eq_zero_outside hU (isClosed_tsupport Φ) hΦ_supp
        (Integrable.mono' (hintK.norm.const_mul M)
          (hintK.aestronglyMeasurable.inner hΦ_cd.continuous.aestronglyMeasurable) ?_)
        fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy.2]
      filter_upwards with x
      rw [Real.norm_eq_abs]
      calc |⟪g x, Φ x⟫_ℝ| ≤ ‖g x‖ * ‖Φ x‖ := abs_real_inner_le_norm _ _
        _ = ‖Φ x‖ * ‖g x‖ := mul_comm _ _
        _ ≤ M * ‖g x‖ := mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
    have hsub : ∫ x in U, (⟪g₁ x, Φ x⟫_ℝ - ⟪g₂ x, Φ x⟫_ℝ) = 0 := by
      rw [integral_sub (hi h₁.2.1) (hi h₂.2.1),
        h₁.2.2 Φ hΦ_cd hΦ_cs hΦ_supp, h₂.2.2 Φ hΦ_cd hΦ_cs hΦ_supp, sub_self]
    have hpt : ∀ x, ⟪g₁ x, Φ x⟫_ℝ - ⟪g₂ x, Φ x⟫_ℝ = φ x * (g₁ x j - g₂ x j) := fun x ↦ by
      simp [Φ, PiLp.inner_apply, mul_sub]
    simp_rw [hpt, ← smul_eq_mul] at hsub
    rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)]]
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  rw [← ae_all_iff] at hcoord
  filter_upwards [hcoord] with x hx hxU
  ext j
  exact sub_eq_zero.mp (hx j hxU)

/-- Canonical weak horizontal gradient of `u` on `U` (equal to `0` if none exists). -/
noncomputable def canonicalXGrad
    (X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
  @dite _ (∃ g, HasWeakXGradOn X U u g) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

lemma hasWeakXGradOn_canonicalXGrad
    {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∃ g, HasWeakXGradOn X U u g) : HasWeakXGradOn X U u (canonicalXGrad X U u) := by
  unfold canonicalXGrad
  rw [dite_eq_left h]
  exact Classical.choose_spec h

lemma canonicalXGrad_ae_eq (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hg : HasWeakXGradOn X U u g) :
    canonicalXGrad X U u =ᵐ[volume.restrict U] g :=
  hasWeakXGradOn_unique_ae hU (hasWeakXGradOn_canonicalXGrad ⟨g, hg⟩) hg

end WeakCalculus

/-! ### 3. Radial mollification and Friedrichs commutator estimates -/

section Mollification

variable {X : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
variable {U V W : Set (EuclideanSpace ℝ (Fin n))}

private lemma locallyIntegrable_indicator_of_compactlyContained
    {E : Type*} [NormedAddCommGroup E]
    (hWU : CompactlyContained W U) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrable (W.indicator f) volume := by
  have hint : IntegrableOn f W volume :=
    ((hf.mono_set hWU.closure_subset).integrableOn_isCompact hWU.isCompact_closure).mono_set
      subset_closure
  exact (hint.integrable_indicator hWU.isOpen.measurableSet).locallyIntegrable

private lemma locallyIntegrable_indicator_of_continuousOn
    (hWU : CompactlyContained W U) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContinuousOn u U) :
    LocallyIntegrable (W.indicator u) volume := by
  have hint : IntegrableOn u W volume :=
    ((hu.mono hWU.closure_subset).integrableOn_compact hWU.isCompact_closure).mono_set
      subset_closure
  exact (hint.integrable_indicator hWU.isOpen.measurableSet).locallyIntegrable

/-- If `W ⋐ U` and `u` is locally integrable on `U`, then `mollifyScalar W δ u` is `C^∞` on all
of `ℝⁿ` for every `δ > 0`. -/
theorem contDiff_mollifyScalar (hWU : CompactlyContained W U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : LocallyIntegrableOn u U volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyScalar W δ u) :=
  contDiff_radialMollification hδ
    (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
    contDiff_normalizedRadialBump
    (locallyIntegrable_indicator_of_compactlyContained hWU hu)

/-- `mollifyScalar W δ u` is `C^∞` on `ℝⁿ` when `u` is continuous on `U`. -/
theorem contDiff_mollifyScalar_of_continuousOn (hWU : CompactlyContained W U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U)
    {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyScalar W δ u) :=
  contDiff_radialMollification hδ
    (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
    contDiff_normalizedRadialBump
    (locallyIntegrable_indicator_of_continuousOn hWU hu)

/-- Coordinatewise `mollifyVec W δ g` is `C^∞` on `ℝⁿ` for `W ⋐ U`, `g` locally integrable on
`U`, and `δ > 0`. -/
theorem contDiff_mollifyVec (hWU : CompactlyContained W U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : LocallyIntegrableOn g U volume) {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyVec W δ g) := by
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun x j ↦ mollifyScalar W δ (fun y ↦ g y j) x) :=
    contDiff_pi.mpr fun j ↦ contDiff_mollifyScalar hWU (fun x hx ↦ by
      obtain ⟨s, hs, hi⟩ := hg x hx
      exact ⟨s, hs, (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integrable_comp hi⟩)
      hδ
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.contDiff.comp hpi

private lemma integral_rescaled_normalizedRadialBump {δ : ℝ} (hδ : 0 < δ) :
    ∫ y : EuclideanSpace ℝ (Fin n), rescaledMollifier normalizedRadialBump δ y = 1 :=
  (integral_rescaledMollifier hδ).trans integral_normalizedRadialBump

private lemma integrable_rescaled_normalizedRadialBump {δ : ℝ} (hδ : 0 < δ) :
    Integrable (rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ)
      volume :=
  integrable_rescaledMollifier hδ integrable_normalizedRadialBump

private lemma rescaled_normalizedRadialBump_eq_zero {δ : ℝ} (hδ : 0 < δ)
    {y : EuclideanSpace ℝ (Fin n)} (hy : δ ≤ ‖y‖) :
    rescaledMollifier normalizedRadialBump δ y = 0 :=
  rescaledMollifier_eq_zero_of_le_norm hδ (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hy

private lemma rescaled_normalizedRadialBump_nonneg {δ : ℝ} (hδ : 0 ≤ δ)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ rescaledMollifier normalizedRadialBump δ y :=
  rescaledMollifier_nonneg hδ normalizedRadialBump_nonneg y

/-- When `closedBall x δ ⊆ W` and `g` is locally integrable on `U` (`W ⋐ U`), `mollifyVec W δ g x`
equals `∫ y, rescaledMollifier normalizedRadialBump δ (x - y) • g y`, with the kernel supported
in `ball x δ` and integrating to `1`. -/
theorem mollifyVec_eq_integral_ball (hWU : CompactlyContained W U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hg : LocallyIntegrableOn g U volume) {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : Metric.closedBall x δ ⊆ W) :
    mollifyVec W δ g x =
      ∫ y, rescaledMollifier normalizedRadialBump δ (x - y) • g y := by
  have hRHS_int : Integrable (fun y ↦ rescaledMollifier normalizedRadialBump δ (x - y) • g y)
      volume := by
    have hcs : HasCompactSupport (rescaledMollifier
        (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ) :=
      hasCompactSupport_rescaledMollifier hδ (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
    have hsupp_sub : tsupport (fun y ↦ rescaledMollifier
        (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ (x - y)) ⊆ Metric.closedBall x δ :=
      fun y hy ↦ by
        have hcomp_sub := tsupport_comp_subset_preimage
          (rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ)
          (f := fun z ↦ x - z) (by fun_prop) hy
        have hsupp_r : tsupport (rescaledMollifier
            (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ) ⊆ Metric.closedBall 0 δ :=
          closure_minimal ((support_rescaledMollifier_subset_ball hδ
            (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)).trans
              Metric.ball_subset_closedBall) Metric.isClosed_closedBall
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hsupp_r hcomp_sub
    have hcont_k : Continuous (fun y ↦ rescaledMollifier
        (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ (x - y)) :=
      ((contDiff_rescaledMollifier δ (contDiff_normalizedRadialBump (n := 0))).continuous).comp
        (continuous_const.sub continuous_id)
    have hcs_k : HasCompactSupport (fun y ↦ rescaledMollifier
        (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ (x - y)) :=
      hcs.comp_homeomorph (Homeomorph.subLeft x)
    have hloc : LocallyIntegrableOn g (Metric.closedBall x δ) volume :=
      hg.mono_set (hx.trans hWU.subset)
    have hres_int := hloc.integrableOn_isCompact (isCompact_closedBall x δ)
    obtain ⟨M, hM⟩ := hcs_k.exists_bound_of_continuous hcont_k
    have hball_int : IntegrableOn (fun y ↦ rescaledMollifier normalizedRadialBump δ (x - y) • g y)
        (Metric.closedBall x δ) volume := by
      refine Integrable.mono' (hres_int.norm.const_mul M)
        (hcont_k.aestronglyMeasurable.smul hres_int.aestronglyMeasurable) ?_
      filter_upwards with y
      calc ‖rescaledMollifier normalizedRadialBump δ (x - y) • g y‖
          = ‖rescaledMollifier normalizedRadialBump δ (x - y)‖ * ‖g y‖ := norm_smul _ _
        _ ≤ M * ‖g y‖ := mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
    refine (hball_int.integrable_indicator Metric.isClosed_closedBall.measurableSet).congr
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Metric.closedBall x δ
    · simp [hy]
    · have hnot : y ∉ Metric.closedBall x δ := hy
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hnot
      push Not at hnot
      have h0 : rescaledMollifier normalizedRadialBump δ (x - y) = 0 :=
        rescaled_normalizedRadialBump_eq_zero hδ hnot.le
      rw [Set.indicator_of_notMem hy, h0, zero_smul]
  ext j
  rw [mollifyVec_apply, mollifyScalar_apply, radialMollification_apply]
  have hproj := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).integral_comp_comm
    hRHS_int
  change ∫ y, (rescaledMollifier normalizedRadialBump δ (x - y) • g y) j =
      (∫ y, rescaledMollifier normalizedRadialBump δ (x - y) • g y) j at hproj
  rw [← hproj]
  have hsub_eq : ∫ y, W.indicator (fun z ↦ g z j) (x - y) *
      rescaledMollifier normalizedRadialBump δ y =
      ∫ y, W.indicator (fun z ↦ g z j) y *
        rescaledMollifier normalizedRadialBump δ (x - y) := by
    have h1 := MeasureTheory.integral_sub_left_eq_self
      (fun y ↦ W.indicator (fun z ↦ g z j) (x - y) *
        rescaledMollifier normalizedRadialBump δ y) volume x
    simpa [sub_sub_cancel] using h1.symm
  rw [hsub_eq]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Metric.closedBall x δ
  · have hyW : y ∈ W := hx hy
    simp [Set.indicator_of_mem hyW, smul_eq_mul, mul_comm]
  · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
    push Not at hy
    have hρ0 : rescaledMollifier normalizedRadialBump δ (x - y) = 0 :=
      rescaled_normalizedRadialBump_eq_zero hδ hy.le
    rw [hρ0, mul_zero, zero_smul, PiLp.zero_apply]

/-- Uniform convergence of `mollifyScalar W δ u` to `u` on `closure V` as `δ → 0⁺` when
`V ⋐ W ⋐ U` and `u` is continuous on `U`. -/
theorem tendstoUniformlyOn_mollifyScalar (hVW : CompactlyContained V W)
    (hWU : CompactlyContained W U) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U) :
    TendstoUniformlyOn (fun δ ↦ mollifyScalar W δ u) u (𝓝[>] (0 : ℝ)) (closure V) := by
  obtain ⟨δ₀, hδ₀, hδ₀W⟩ := hVW.isCompact_closure.exists_cthickening_subset_open
    hWU.isOpen hVW.closure_subset
  have huc : UniformContinuousOn u (closure W) :=
    hWU.isCompact_closure.uniformContinuousOn_of_continuous (hu.mono hWU.closure_subset)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₀ hη)] with δ hδ_ball hδ_pos_mem x hx
  have hδ_pos : 0 < δ := hδ_pos_mem
  have hδ_lt : δ < min δ₀ η := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hδ_ball
    exact hδ_ball
  have hδ_lt_δ₀ : δ < δ₀ := hδ_lt.trans_le (min_le_left _ _)
  have hδ_lt_η : δ < η := hδ_lt.trans_le (min_le_right _ _)
  have hxW : x ∈ closure W := subset_closure (hVW.closure_subset hx)
  have hconst : u x = ∫ y : EuclideanSpace ℝ (Fin n),
      u x * rescaledMollifier normalizedRadialBump δ y := by
    rw [integral_const_mul, integral_rescaled_normalizedRadialBump hδ_pos, mul_one]
  have hint_sub : Integrable (fun y ↦ ((W.indicator u) (x - y) - u x) *
      rescaledMollifier normalizedRadialBump δ y) volume := by
    have h1 := integrable_mul_rescaledMollifier_of_locallyIntegrable hδ_pos
      (contDiff_normalizedRadialBump (n := 0)).continuous
      (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
      (locallyIntegrable_indicator_of_continuousOn hWU hu) x
    have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        u x * rescaledMollifier normalizedRadialBump δ y) volume :=
      (integrable_rescaled_normalizedRadialBump hδ_pos).const_mul _
    exact (h1.sub h2).congr (Eventually.of_forall fun y ↦ by rw [Pi.sub_apply]; ring)
  have hint_bound : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (ε / 2) * rescaledMollifier normalizedRadialBump δ y) volume :=
    (integrable_rescaled_normalizedRadialBump hδ_pos).const_mul _
  rw [Real.dist_eq, abs_sub_comm, mollifyScalar_apply, radialMollification_apply, hconst,
    ← integral_sub
      (integrable_mul_rescaledMollifier_of_locallyIntegrable hδ_pos
        (contDiff_normalizedRadialBump (n := 0)).continuous
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
        (locallyIntegrable_indicator_of_continuousOn hWU hu) x)
      ((integrable_rescaled_normalizedRadialBump hδ_pos).const_mul _)]
  simp_rw [← sub_mul]
  have hle : ∫ y : EuclideanSpace ℝ (Fin n),
        ‖(W.indicator u (x - y) - u x) * rescaledMollifier normalizedRadialBump δ y‖ ≤
      ∫ y : EuclideanSpace ℝ (Fin n),
        (ε / 2) * rescaledMollifier normalizedRadialBump δ y := by
    refine integral_mono hint_sub.norm hint_bound fun y ↦ ?_
    rw [norm_mul, Real.norm_of_nonneg (rescaled_normalizedRadialBump_nonneg hδ_pos.le y)]
    by_cases hy : δ ≤ ‖y‖
    · rw [rescaled_normalizedRadialBump_eq_zero hδ_pos hy, mul_zero, mul_zero]
    · push Not at hy
      have hxy_W : x - y ∈ W := hδ₀W (Metric.mem_cthickening_of_dist_le (x - y) x δ₀
        (closure V) hx (by simpa [dist_eq_norm] using (hy.le.trans hδ_lt_δ₀.le)))
      have hdist : dist (x - y) x < η := by simpa [dist_eq_norm] using hy.trans hδ_lt_η
      have hosc : ‖u (x - y) - u x‖ ≤ ε / 2 :=
        (hη_unif (x - y) (subset_closure hxy_W) x hxW hdist).le
      rw [Set.indicator_of_mem hxy_W]
      exact mul_le_mul_of_nonneg_right hosc (rescaled_normalizedRadialBump_nonneg hδ_pos.le y)
  have hbound_val : ∫ y : EuclideanSpace ℝ (Fin n),
      (ε / 2) * rescaledMollifier normalizedRadialBump δ y = ε / 2 := by
    rw [integral_const_mul, integral_rescaled_normalizedRadialBump hδ_pos, mul_one]
  exact (norm_integral_le_integral_norm _).trans_lt
    ((hle.trans_eq hbound_val).trans_lt (half_lt_self hε))

private lemma fderiv_rescaled_normalizedRadialBump_bound (δ : ℝ) (hδ : 0 < δ) :
    ∫ y : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (rescaledMollifier normalizedRadialBump δ) y‖ =
      δ⁻¹ * mollifierFirstDerivConst (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have h_pt : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖fderiv ℝ (rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ) y‖ =
      (δ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) * δ⁻¹) *
        ‖fderiv ℝ (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) (δ⁻¹ • y)‖ := fun y ↦ by
    have h_eq : rescaledMollifier (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) δ =
        fun z ↦ δ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) *
          normalizedRadialBump (δ⁻¹ • z) := by ext z; simp [rescaledMollifier_apply]
    have hcd : DifferentiableAt ℝ (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ)
        (δ⁻¹ • y) :=
      (contDiff_normalizedRadialBump (n := 1)).differentiable one_ne_zero _
    have hcomp : fderiv ℝ (fun z ↦ normalizedRadialBump (δ⁻¹ • z)) y =
        δ⁻¹ • fderiv ℝ (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) (δ⁻¹ • y) := by
      have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ δ⁻¹ • z)
          (δ⁻¹ • ContinuousLinearMap.id ℝ _) y :=
        (hasFDerivAt_id y).const_smul δ⁻¹
      have h2 := hcd.hasFDerivAt.comp y h1
      change fderiv ℝ (normalizedRadialBump ∘ fun z ↦ δ⁻¹ • z) y = _
      rw [h2.fderiv]; ext v; simp
    have h_const : fderiv ℝ (fun z ↦ δ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) *
          normalizedRadialBump (δ⁻¹ • z)) y =
        δ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)) •
          fderiv ℝ (fun z ↦ normalizedRadialBump (δ⁻¹ • z)) y :=
      fderiv_const_mul (hcd.comp y (differentiableAt_id.const_smul δ⁻¹))
        (δ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)))
    rw [h_eq, h_const, hcomp, smul_smul, norm_smul, Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hδ.le _) (inv_nonneg.mpr hδ.le))]
  simp_rw [h_pt]
  rw [integral_const_mul]
  have hscale := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖fderiv ℝ normalizedRadialBump y‖) δ⁻¹
    (hR := inv_nonneg.mpr hδ.le)
  rw [hscale, smul_eq_mul, inv_pow, inv_inv, Real.rpow_neg hδ.le, Real.rpow_natCast,
    ← mollifierFirstDerivConst_def]
  have hne : δ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≠ 0 :=
    pow_ne_zero _ hδ.ne'
  calc ((δ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ * δ⁻¹) *
        (δ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) *
          mollifierFirstDerivConst (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ))
      = ((δ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ *
          δ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) *
          (δ⁻¹ * mollifierFirstDerivConst
            (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ)) := by ring
    _ = δ⁻¹ * mollifierFirstDerivConst
          (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) := by
        rw [inv_mul_cancel₀ hne, one_mul]

/-- Exact Friedrichs commutator identity on `V ⋐ W ⋐ U`: for `0 < δ < δ₀` with
`cthickening δ₀ (closure V) ⊆ W`, `X_j (mollifyScalar W δ u)(x) - mollifyVec W δ g x j` equals
`∫ y, (u (x - y) - u x) * (fderiv ℝ ρ_δ y (X j x - X j (x - y)) + ρ_δ y * div(X_j)(x - y))`. -/
private lemma friedrichs_commutator_identity
    (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    (hWU : CompactlyContained W U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hwg : HasWeakXGradOn X U u g)
    {δ δ₀ : ℝ} (hδ₀ : Metric.cthickening δ₀ (closure V) ⊆ W) (hδ : 0 < δ) (hδ_lt : δ < δ₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) (j : Fin m) :
    classicalXGrad X (mollifyScalar W δ u) x j - mollifyVec W δ g x j =
      ∫ y : EuclideanSpace ℝ (Fin n), (u (x - y) - u x) *
        (fderiv ℝ (rescaledMollifier normalizedRadialBump δ) y (X j x - X j (x - y)) +
          rescaledMollifier normalizedRadialBump δ y *
            ∑ i : Fin n, fderiv ℝ (fun z ↦ X j z i) (x - y) (EuclideanSpace.single i 1)) := by
  let ρδ : EuclideanSpace ℝ (Fin n) → ℝ := rescaledMollifier normalizedRadialBump δ
  have hρ_supp : ∀ y : EuclideanSpace ℝ (Fin n), 1 ≤ ‖y‖ → normalizedRadialBump y = 0 :=
    fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm
  have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρδ := contDiff_rescaledMollifier δ contDiff_normalizedRadialBump
  have hρ_cs : HasCompactSupport ρδ := hasCompactSupport_rescaledMollifier hδ hρ_supp
  have htsupp_ρ : tsupport ρδ ⊆ Metric.closedBall 0 δ :=
    closure_minimal ((support_rescaledMollifier_subset_ball hδ hρ_supp).trans
      Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ ρδ (x - z) • EuclideanSpace.single j (1 : ℝ)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ((hρ_cd.comp (contDiff_const.sub contDiff_id)).of_le (by simp)).smul contDiff_const
  have hφ_cs : HasCompactSupport φ := (hρ_cs.comp_homeomorph (Homeomorph.subLeft x)).smul_right
  have htsupp_φ_ball : tsupport φ ⊆ Metric.closedBall x δ := fun z hz ↦ by
    have hz1 := tsupport_smul_subset_left (fun z ↦ ρδ (x - z))
      (fun _ ↦ EuclideanSpace.single j (1 : ℝ)) hz
    have hz2 := tsupport_comp_subset_preimage ρδ (f := fun z ↦ x - z) (by fun_prop) hz1
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using htsupp_ρ hz2
  have hball_W : Metric.closedBall x δ ⊆ W := fun z hz ↦ hδ₀ <|
    Metric.mem_cthickening_of_dist_le z x δ₀ (closure V) (subset_closure hx)
      ((Metric.mem_closedBall.mp hz).trans hδ_lt.le)
  have hφ_supp : tsupport φ ⊆ U := htsupp_φ_ball.trans (hball_W.trans hWU.subset)
  have hweak := hwg.2.2 φ hφ_cd hφ_cs hφ_supp
  have hu_ind_loc : LocallyIntegrable (W.indicator u) volume :=
    locallyIntegrable_indicator_of_compactlyContained hWU hwg.1
  have hfd_cs : HasCompactSupport (fderiv ℝ ρδ) := hρ_cs.fderiv ℝ
  have hfd_cont : Continuous (fderiv ℝ ρδ) := (hρ_cd.of_le (by simp)).continuous_fderiv one_ne_zero
  have hsupp_fd : tsupport (fderiv ℝ ρδ) ⊆ Metric.closedBall 0 δ :=
    (tsupport_fderiv_subset ℝ).trans htsupp_ρ
  have hu_cb : IntegrableOn (W.indicator u) (Metric.closedBall x δ) volume :=
    hu_ind_loc.integrableOn_isCompact (isCompact_closedBall x δ)
  have hu_sub_cb : IntegrableOn (fun y ↦ W.indicator u (x - y)) (Metric.closedBall 0 δ) volume := by
    have hpre : (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) ⁻¹' Metric.closedBall x δ =
        Metric.closedBall 0 δ := by ext y; simp [Metric.mem_closedBall, dist_eq_norm]
    rw [IntegrableOn, ← hpre]
    exact ((Measure.measurePreserving_sub_left volume x).integrableOn_comp_preimage
      (Homeomorph.subLeft x).measurableEmbedding).mpr hu_cb
  have hgrad_moll : classicalXGrad X (mollifyScalar W δ u) x j =
      ∫ y : EuclideanSpace ℝ (Fin n),
        W.indicator u (x - y) * fderiv ℝ ρδ y (X j x) := by
    rw [classicalXGrad_apply, mollifyScalar_def,
      fderiv_radialMollification_eq_integral hδ hρ_supp (contDiff_normalizedRadialBump (n := 1))
        hu_ind_loc x]
    have hint_f : Integrable (fun y ↦ W.indicator u (x - y) • fderiv ℝ ρδ y) volume := by
      obtain ⟨M, hM⟩ := hfd_cs.exists_bound_of_continuous hfd_cont
      refine Integrable.mono' (hu_sub_cb.integrable_indicator
        Metric.isClosed_closedBall.measurableSet |>.norm.const_mul M)
        ((hu_ind_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).smul
          hfd_cont.aestronglyMeasurable) ?_
      filter_upwards with y
      by_cases hy : y ∈ Metric.closedBall 0 δ
      · rw [norm_smul, Real.norm_eq_abs, Set.indicator_of_mem hy, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)
      · have hnot : y ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦ hy (hsupp_fd hm)
        have hfd0 : fderiv ℝ ρδ y = 0 := image_eq_zero_of_notMem_tsupport hnot
        rw [hfd0, smul_zero, norm_zero]
        exact mul_nonneg (by have := norm_nonneg (fderiv ℝ ρδ 0); exact (hM 0).trans' this)
          (norm_nonneg _)
    rw [ContinuousLinearMap.integral_apply hint_f (X j x)]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp [smul_eq_mul])
  have hdiv_φ : ∀ z ∈ U, horizDiv X φ z =
      -(fderiv ℝ ρδ (x - z) (X j z)) +
        ρδ (x - z) * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) z (EuclideanSpace.single i 1) := by
    intro z hz
    rw [horizDiv_def]
    have hXi := contDiffOn_coord_X hX
    have hterm : ∀ i : Fin n,
        fderiv ℝ (fun y ↦ ∑ j' : Fin m, φ y j' * X j' y i) z (EuclideanSpace.single i 1) =
        -(fderiv ℝ ρδ (x - z) (EuclideanSpace.single i 1)) * X j z i +
          ρδ (x - z) * fderiv ℝ (fun w ↦ X j w i) z (EuclideanSpace.single i 1) := fun i ↦ by
      have heq_fn : (fun y ↦ ∑ j' : Fin m, φ y j' * X j' y i) =
          fun y ↦ ρδ (x - y) * X j y i := by ext y; simp [φ]
      rw [heq_fn]
      have h1 : HasFDerivAt (fun y ↦ ρδ (x - y)) (-(fderiv ℝ ρδ (x - z))) z := by
        have hs : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y)
            (-ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).const_sub x
        have hcomp := ((hρ_cd.differentiable (by simp) (x - z)).hasFDerivAt).comp z hs
        change HasFDerivAt (ρδ ∘ fun y ↦ x - y) _ z
        convert hcomp using 1; ext v; simp
      have h2 : DifferentiableAt ℝ (fun w ↦ X j w i) z :=
        ((hXi j i).differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
      have hfd := fderiv_fun_mul h1.differentiableAt h2
      rw [h1.fderiv] at hfd
      rw [hfd, add_apply, smul_apply, smul_apply, neg_apply, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    have hdecomp : X j z = ∑ i : Fin n, (X j z i) • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_rhs => rw [hdecomp]
    simp [map_sum, map_smul, Finset.sum_neg_distrib, mul_comm]
  have hmoll_g : mollifyVec W δ g x j = ∫ x' in U, ⟪g x', φ x'⟫_ℝ := by
    have hpt : ∀ x' ∈ U, ⟪g x', φ x'⟫_ℝ = ρδ (x - x') * g x' j := fun x' _ ↦ by
      simp [φ, PiLp.inner_apply, mul_comm]
    rw [setIntegral_congr_fun hU.measurableSet hpt,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x' hx' ↦ by
        have hnot : x' ∉ Metric.closedBall x δ := fun hm ↦ hx' (hWU.subset (hball_W hm))
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hnot; push Not at hnot
        have hρ0 : ρδ (x - x') = 0 := rescaled_normalizedRadialBump_eq_zero hδ hnot.le
        simp [hρ0])]
    rw [mollifyVec_apply, mollifyScalar_apply, radialMollification_apply]
    have hsub_g : ∫ y, W.indicator (fun z ↦ g z j) (x - y) * ρδ y =
        ∫ y, W.indicator (fun z ↦ g z j) y * ρδ (x - y) := by
      have h1 := MeasureTheory.integral_sub_left_eq_self
        (fun y ↦ W.indicator (fun z ↦ g z j) (x - y) * ρδ y) volume x
      simpa [sub_sub_cancel] using h1.symm
    rw [hsub_g]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Metric.closedBall x δ
    · simp [Set.indicator_of_mem (hball_W hy), mul_comm]
    · rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy; push Not at hy
      have hρ0 : ρδ (x - y) = 0 := rescaled_normalizedRadialBump_eq_zero hδ hy.le
      rw [hρ0, mul_zero, zero_mul]
  have hRHS_eq : (-∫ z in U, u z * horizDiv X φ z) =
      ∫ y : EuclideanSpace ℝ (Fin n), W.indicator u (x - y) *
        (fderiv ℝ ρδ y (X j (x - y)) -
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
            (EuclideanSpace.single i 1)) := by
    rw [setIntegral_congr_fun hU.measurableSet (fun z hz ↦ by rw [hdiv_φ z hz]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
        have hnot : z ∉ Metric.closedBall x δ := fun hm ↦ hz (hWU.subset (hball_W hm))
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hnot; push Not at hnot
        have hρ0 : ρδ (x - z) = 0 := rescaled_normalizedRadialBump_eq_zero hδ hnot.le
        have hnot_fd : x - z ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦
          hnot.not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hsupp_fd hm)
        have hfd0 : fderiv ℝ ρδ (x - z) = 0 := image_eq_zero_of_notMem_tsupport hnot_fd
        simp [hρ0, hfd0])]
    rw [← MeasureTheory.integral_sub_left_eq_self
      (fun z ↦ u z * (-(fderiv ℝ ρδ (x - z) (X j z)) +
        ρδ (x - z) * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) z (EuclideanSpace.single i 1)))
      volume x, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Metric.closedBall 0 δ
    · have hyx : x - y ∈ W := hball_W (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
      rw [Set.indicator_of_mem hyx, sub_sub_cancel]
      ring
    · have hnot_fd : y ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦ hy (hsupp_fd hm)
      rw [Metric.mem_closedBall, dist_zero_right] at hy; push Not at hy
      have hρ0 : ρδ y = 0 := rescaled_normalizedRadialBump_eq_zero hδ hy.le
      have hfd0 : fderiv ℝ ρδ y = 0 := image_eq_zero_of_notMem_tsupport hnot_fd
      rw [sub_sub_cancel, hρ0, hfd0, zero_apply, zero_mul, neg_zero, add_zero, mul_zero,
        neg_zero, sub_zero, mul_zero]
  have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ ρδ y (X j x)) volume :=
    ((hfd_cont.clm_apply continuous_const).integrable_of_hasCompactSupport
      (hfd_cs.mono fun y hy ↦ by
        rw [Function.mem_support] at hy ⊢; intro h0; apply hy; simp [h0]))
  have hmaps_ball : MapsTo (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) (Metric.closedBall 0 δ) U :=
    fun y hy ↦ hWU.subset (hball_W (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy))
  have hcont_k2 : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      -(fderiv ℝ ρδ y (X j (x - y))) +
        ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
          (EuclideanSpace.single i 1)) (Metric.closedBall 0 δ) := by
    have hcont_X : ContinuousOn (fun y ↦ X j (x - y)) (Metric.closedBall 0 δ) :=
      (hX j).continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps_ball
    have hcont_divX : ContinuousOn (fun y ↦
        ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y) (EuclideanSpace.single i 1))
        (Metric.closedBall 0 δ) := by
      have hterm : ∀ i : Fin n, ContinuousOn (fun y ↦
          fderiv ℝ (fun w ↦ X j w i) (x - y) (EuclideanSpace.single i 1))
          (Metric.closedBall 0 δ) := fun i ↦ by
        have hcf : ContinuousOn (fderiv ℝ (fun w ↦ X j w i)) U :=
          ((contDiffOn_coord_X hX j i).continuousOn_fderivWithin hU.uniqueDiffOn
            le_rfl).congr fun w hw ↦ (fderivWithin_of_isOpen hU hw).symm
        exact ((ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single i 1)).continuous.comp_continuousOn
          (hcf.comp (continuous_const.sub continuous_id).continuousOn hmaps_ball))
      change ContinuousOn (fun y ↦ ∑ i : Fin n,
        fderiv ℝ (fun w ↦ X j w i) (x - y) (EuclideanSpace.single i 1)) (Metric.closedBall 0 δ)
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp [continuousOn_const])
        fun i s hi hs ↦ by simp_rw [Finset.sum_insert hi]; exact (hterm i).add hs
    exact (hfd_cont.continuousOn.clm_apply hcont_X).neg.add
      (hρ_cd.continuous.continuousOn.mul hcont_divX)
  have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      -(fderiv ℝ ρδ y (X j (x - y))) +
        ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
          (EuclideanSpace.single i 1)) volume := by
    have hbi : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        -(fderiv ℝ ρδ y (X j (x - y))) +
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
            (EuclideanSpace.single i 1)) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ)
        volume :=
      hcont_k2.integrableOn_compact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) δ)
    refine (hbi.integrable_indicator Metric.isClosed_closedBall.measurableSet).congr
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Metric.closedBall 0 δ
    · simp [hy]
    · have hnot_fd : y ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦ hy (hsupp_fd hm)
      rw [Metric.mem_closedBall, dist_zero_right] at hy; push Not at hy
      have hρ0 : ρδ y = 0 := rescaled_normalizedRadialBump_eq_zero hδ hy.le
      have hfd0 : fderiv ℝ ρδ y = 0 := image_eq_zero_of_notMem_tsupport hnot_fd
      have hnot_ball : y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      rw [Set.indicator_of_notMem hnot_ball, hρ0, hfd0, zero_apply, neg_zero, zero_mul, add_zero]
  have hzero_const : ∫ y : EuclideanSpace ℝ (Fin n), u x *
      (fderiv ℝ ρδ y (X j x - X j (x - y)) +
        ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
          (EuclideanSpace.single i 1)) = 0 := by
    have h1 : ∫ y : EuclideanSpace ℝ (Fin n), fderiv ℝ ρδ y (X j x) = 0 := by
      have hint : Integrable (fderiv ℝ ρδ) volume :=
        hfd_cont.integrable_of_hasCompactSupport hfd_cs
      rw [← ContinuousLinearMap.integral_apply hint (X j x),
        hρ_cs.integral_fderiv_eq_zero (hρ_cd.of_le (by simp)), zero_apply]
    have h2 : ∫ y : EuclideanSpace ℝ (Fin n),
        (-(fderiv ℝ ρδ y (X j (x - y))) +
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
            (EuclideanSpace.single i 1)) = 0 := by
      have hdiv0 := integral_horizDiv_eq_zero hU hX hφ_cd hφ_cs hφ_supp
      rw [setIntegral_congr_fun hU.measurableSet (fun z hz ↦ hdiv_φ z hz),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
          have hnot : z ∉ Metric.closedBall x δ := fun hm ↦ hz (hWU.subset (hball_W hm))
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hnot; push Not at hnot
          have hρ0 : ρδ (x - z) = 0 := rescaled_normalizedRadialBump_eq_zero hδ hnot.le
          have hnot_fd : x - z ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦
            hnot.not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hsupp_fd hm)
          have hfd0 : fderiv ℝ ρδ (x - z) = 0 := image_eq_zero_of_notMem_tsupport hnot_fd
          simp [hρ0, hfd0]),
        ← MeasureTheory.integral_sub_left_eq_self _ volume x] at hdiv0
      have hdiv0' : ∫ y : EuclideanSpace ℝ (Fin n),
          (-(fderiv ℝ ρδ y (X j (x - y))) +
            ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
              (EuclideanSpace.single i 1)) = 0 := by
        rw [← hdiv0]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [sub_sub_cancel]
      exact hdiv0'
    have hadd := integral_add hint1 hint2
    rw [h1, h2, add_zero] at hadd
    have hpt_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ ρδ y (X j x) + (-(fderiv ℝ ρδ y (X j (x - y))) +
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
            (EuclideanSpace.single i 1))) =
        fun y ↦ fderiv ℝ ρδ y (X j x - X j (x - y)) +
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
            (EuclideanSpace.single i 1) := by
      ext y; rw [map_sub]; ring
    rw [hpt_eq] at hadd
    rw [integral_const_mul, hadd, mul_zero]
  have hint_u1 : Integrable (fun y ↦ W.indicator u (x - y) * fderiv ℝ ρδ y (X j x)) volume := by
    obtain ⟨M, hM⟩ := hfd_cs.exists_bound_of_continuous hfd_cont
    refine Integrable.mono' ((hu_sub_cb.integrable_indicator
      Metric.isClosed_closedBall.measurableSet).norm.const_mul (M * ‖X j x‖))
      (((hu_ind_loc.aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)).mul
        ((hfd_cont.clm_apply continuous_const).aestronglyMeasurable)) ?_
    filter_upwards with y
    by_cases hy : y ∈ Metric.closedBall 0 δ
    · rw [Set.indicator_of_mem hy]
      have h1 : ‖fderiv ℝ ρδ y (X j x)‖ ≤ M * ‖X j x‖ :=
        ((fderiv ℝ ρδ y).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))
      calc ‖W.indicator u (x - y) * fderiv ℝ ρδ y (X j x)‖
          = ‖W.indicator u (x - y)‖ * ‖fderiv ℝ ρδ y (X j x)‖ := norm_mul _ _
        _ ≤ ‖W.indicator u (x - y)‖ * (M * ‖X j x‖) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = (M * ‖X j x‖) * ‖W.indicator u (x - y)‖ := mul_comm _ _
    · have hnot : y ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦ hy (hsupp_fd hm)
      have hfd0 : fderiv ℝ ρδ y = 0 := image_eq_zero_of_notMem_tsupport hnot
      rw [hfd0, zero_apply, mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (by
        have := norm_nonneg (fderiv ℝ ρδ (0 : EuclideanSpace ℝ (Fin n)))
        exact (hM (0 : EuclideanSpace ℝ (Fin n))).trans' this) (norm_nonneg _))
        (norm_nonneg _)
  have hint_u2 : Integrable (fun y ↦ W.indicator u (x - y) *
      (fderiv ℝ ρδ y (X j (x - y)) -
        ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
          (EuclideanSpace.single i 1))) volume := by
    have hcont_k : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ ρδ y (X j (x - y)) -
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
            (EuclideanSpace.single i 1)) (Metric.closedBall 0 δ) := by
      refine hcont_k2.neg.congr fun y _ ↦ ?_
      rw [Pi.neg_apply]
      ring
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) δ).exists_bound_of_continuousOn hcont_k
    have hball_int : IntegrableOn (fun y ↦ W.indicator u (x - y) *
        (fderiv ℝ ρδ y (X j (x - y)) -
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
            (EuclideanSpace.single i 1))) (Metric.closedBall 0 δ) volume := by
      refine Integrable.mono' (hu_sub_cb.norm.const_mul (max M 0))
        ((hu_sub_cb.aestronglyMeasurable).mul
          (hcont_k.aestronglyMeasurable Metric.isClosed_closedBall.measurableSet)) ?_
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left _ _)) (norm_nonneg _)
    refine (hball_int.integrable_indicator Metric.isClosed_closedBall.measurableSet).congr
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Metric.closedBall 0 δ
    · simp [hy]
    · have hnot_fd : y ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦ hy (hsupp_fd hm)
      rw [Metric.mem_closedBall, dist_zero_right] at hy; push Not at hy
      have hρ0 : ρδ y = 0 := rescaled_normalizedRadialBump_eq_zero hδ hy.le
      have hfd0 : fderiv ℝ ρδ y = 0 := image_eq_zero_of_notMem_tsupport hnot_fd
      have hnot_ball : y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      rw [Set.indicator_of_notMem hnot_ball, hρ0, hfd0, zero_apply, zero_mul, sub_self, mul_zero]
  have hint_const : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ u x *
      (fderiv ℝ ρδ y (X j x - X j (x - y)) +
        ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
          (EuclideanSpace.single i 1))) volume := by
    have hsum_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ ρδ y (X j x) + (-(fderiv ℝ ρδ y (X j (x - y))) +
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
            (EuclideanSpace.single i 1))) volume := hint1.add hint2
    refine (hsum_int.congr (Eventually.of_forall fun y ↦ ?_)).const_mul (u x)
    dsimp only; rw [map_sub]; ring
  have hdiff1 : (∫ y : EuclideanSpace ℝ (Fin n), W.indicator u (x - y) * fderiv ℝ ρδ y (X j x)) -
      ∫ y : EuclideanSpace ℝ (Fin n), W.indicator u (x - y) *
        (fderiv ℝ ρδ y (X j (x - y)) -
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
            (EuclideanSpace.single i 1)) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        (W.indicator u (x - y) * fderiv ℝ ρδ y (X j x) -
          W.indicator u (x - y) *
            (fderiv ℝ ρδ y (X j (x - y)) -
              ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
                (EuclideanSpace.single i 1))) :=
    (integral_sub hint_u1 hint_u2).symm
  have hdiff2 : (∫ y : EuclideanSpace ℝ (Fin n),
        (W.indicator u (x - y) * fderiv ℝ ρδ y (X j x) -
          W.indicator u (x - y) *
            (fderiv ℝ ρδ y (X j (x - y)) -
              ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
                (EuclideanSpace.single i 1)))) -
      ∫ y : EuclideanSpace ℝ (Fin n), u x *
        (fderiv ℝ ρδ y (X j x - X j (x - y)) +
          ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
            (EuclideanSpace.single i 1)) =
      ∫ y : EuclideanSpace ℝ (Fin n),
        ((W.indicator u (x - y) * fderiv ℝ ρδ y (X j x) -
          W.indicator u (x - y) *
            (fderiv ℝ ρδ y (X j (x - y)) -
              ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
                (EuclideanSpace.single i 1))) -
          u x * (fderiv ℝ ρδ y (X j x - X j (x - y)) +
            ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
              (EuclideanSpace.single i 1))) :=
    (integral_sub (hint_u1.sub hint_u2) hint_const).symm
  rw [hgrad_moll, hmoll_g, hweak, hRHS_eq, hdiff1]
  rw [← sub_zero (∫ y : EuclideanSpace ℝ (Fin n),
      (W.indicator u (x - y) * fderiv ℝ ρδ y (X j x) -
        W.indicator u (x - y) *
          (fderiv ℝ ρδ y (X j (x - y)) -
            ρδ y * ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) (x - y)
              (EuclideanSpace.single i 1)))),
    ← hzero_const, hdiff2]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Metric.closedBall 0 δ
  · have hyx : x - y ∈ W := hball_W (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
    simp only [Set.indicator_of_mem hyx, map_sub]
    ring
  · have hnot_fd : y ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦ hy (hsupp_fd hm)
    rw [Metric.mem_closedBall, dist_zero_right] at hy; push Not at hy
    have hρ0 : rescaledMollifier normalizedRadialBump δ y = 0 :=
      rescaled_normalizedRadialBump_eq_zero hδ hy.le
    have hfd0 : fderiv ℝ ρδ y = 0 := image_eq_zero_of_notMem_tsupport hnot_fd
    simp only [ρδ, hρ0, hfd0, zero_apply, zero_mul, mul_zero, add_zero, sub_self]

/-- Uniform Friedrichs commutator estimate (`\eqref{stimadelta}`): if `u` is continuous on `U` with
weak horizontal gradient `g`, `X_j ∈ C¹(U)`, and `V ⋐ W ⋐ U`, then there exist `δ₀ > 0` and a
monotone modulus `w : ℝ → ℝ` with `w(δ) ≥ 0` and `w(δ) → 0` as `δ → 0⁺` such that
`‖classicalXGrad X (mollifyScalar W δ u) x - mollifyVec W δ g x‖ ≤ w δ` for all `x ∈ V` and
`δ ∈ (0, δ₀)`. -/
theorem exists_friedrichs_commutator_modulus
    (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ 1 (X j) U)
    (hVW : CompactlyContained V W) (hWU : CompactlyContained W U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hwg : HasWeakXGradOn X U u g) :
    ∃ δ₀ > 0, ∃ w : ℝ → ℝ, (∀ δ > 0, 0 ≤ w δ) ∧ MonotoneOn w (Set.Ioi 0) ∧
      Tendsto w (𝓝[>] 0) (𝓝 0) ∧
      ∀ δ ∈ Set.Ioo 0 δ₀, ∀ x ∈ V,
        ‖classicalXGrad X (mollifyScalar W δ u) x - mollifyVec W δ g x‖ ≤ w δ := by
  obtain ⟨δ₀, hδ₀, hδ₀W⟩ := hVW.isCompact_closure.exists_cthickening_subset_open
    hWU.isOpen hVW.closure_subset
  have hK_c : IsCompact (closure W) := hWU.isCompact_closure
  have huc : UniformContinuousOn u (closure W) :=
    hK_c.uniformContinuousOn_of_continuous (hu.mono hWU.closure_subset)
  have hX_lip : ∀ j : Fin m, ∃ L : ℝ≥0, ∀ y ∈ closure W, ∀ z ∈ closure W,
      ‖X j y - X j z‖ ≤ L * ‖y - z‖ := by
    intro j
    have hloc : LocallyLipschitzOn (closure W) (X j) := fun y hy ↦ by
      have h1 : ContDiffAt ℝ 1 (X j) y := (hX j).contDiffAt (hU.mem_nhds (hWU.closure_subset hy))
      obtain ⟨K, t, ht, hLip⟩ := h1.exists_lipschitzOnWith
      exact ⟨K, t, nhdsWithin_le_nhds ht, hLip⟩
    obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK_c
    refine ⟨L, fun y hy z hz ↦ ?_⟩
    simpa [dist_eq_norm] using hL.dist_le_mul y hy z hz
  choose LX hLX using hX_lip
  have hdiv_bdd : ∀ j : Fin m, ∃ D : ℝ, 0 ≤ D ∧ ∀ y ∈ closure W,
      |∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) y (EuclideanSpace.single i 1)| ≤ D := fun j ↦ by
    have hcont : ContinuousOn (fun y ↦
        ∑ i : Fin n, fderiv ℝ (fun w ↦ X j w i) y (EuclideanSpace.single i 1)) (closure W) := by
      have hterm : ∀ i : Fin n, ContinuousOn (fun y ↦
          fderiv ℝ (fun w ↦ X j w i) y (EuclideanSpace.single i 1)) U := fun i ↦ by
        have hcf : ContinuousOn (fderiv ℝ (fun w ↦ X j w i)) U :=
          ((contDiffOn_coord_X hX j i).continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
            fun w hw ↦ (fderivWithin_of_isOpen hU hw).symm
        exact (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single i 1)).continuous.comp_continuousOn hcf
      change ContinuousOn (fun y ↦ ∑ i : Fin n,
        fderiv ℝ (fun w ↦ X j w i) y (EuclideanSpace.single i 1)) (closure W)
      refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp [continuousOn_const])
        fun i s hi hs ↦ by
          simp_rw [Finset.sum_insert hi]
          exact ((hterm i).mono hWU.closure_subset).add hs
    obtain ⟨D, hD⟩ := hK_c.exists_bound_of_continuousOn hcont
    exact ⟨max D 0, le_max_right _ _, fun y hy ↦ (hD y hy).trans (le_max_left _ _)⟩
  choose DX hDX0 hDX using hdiv_bdd
  let C1 : ℝ := mollifierFirstDerivConst (normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ)
  let L_max : ℝ := ∑ j : Fin m, (LX j : ℝ)
  let D_max : ℝ := ∑ j : Fin m, DX j
  let C_const : ℝ := Real.sqrt m * (L_max * C1 + D_max)
  let osc : ℝ → ℝ := fun δ ↦ sSup { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
    ‖y - z‖ ≤ δ ∧ r = |u y - u z| }
  have hosc_nonneg : ∀ δ, 0 < δ → 0 ≤ osc δ := fun δ hδ ↦ by
    by_cases hWne : (closure W).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hWne
      refine le_csSup ?_ ⟨y₀, hy₀, y₀, hy₀, by simp [hδ.le], by simp⟩
      obtain ⟨Bu, hBu⟩ := hK_c.exists_bound_of_continuousOn (hu.mono hWU.closure_subset)
      exact ⟨2 * Bu, fun r ⟨y, hy, z, hz, _, hr⟩ ↦ by
        rw [hr]; calc |u y - u z| ≤ ‖u y‖ + ‖u z‖ := abs_sub _ _
          _ ≤ Bu + Bu := add_le_add (hBu y hy) (hBu z hz)
          _ = 2 * Bu := by ring⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hWne
      have : { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W, ‖y - z‖ ≤ δ ∧ r = |u y - u z| } = ∅ := by
        ext r; simp [hWne]
      simp [osc, this]
  have hosc_mono : MonotoneOn osc (Set.Ioi 0) := fun δ₁ hδ₁ δ₂ _ h12 ↦ by
    have hδ₁_pos : 0 < δ₁ := hδ₁
    by_cases hWne : (closure W).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hWne
      refine csSup_le_csSup ?_ ⟨0, y₀, hy₀, y₀, hy₀, by simp [hδ₁_pos.le], by simp⟩ ?_
      · obtain ⟨Bu, hBu⟩ := hK_c.exists_bound_of_continuousOn (hu.mono hWU.closure_subset)
        exact ⟨2 * Bu, fun r ⟨y, hy, z, hz, _, hr⟩ ↦ by
          rw [hr]; calc |u y - u z| ≤ ‖u y‖ + ‖u z‖ := abs_sub _ _
            _ ≤ Bu + Bu := add_le_add (hBu y hy) (hBu z hz)
            _ = 2 * Bu := by ring⟩
      · rintro r ⟨y, hy, z, hz, hle, rfl⟩
        exact ⟨y, hy, z, hz, hle.trans h12, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hWne
      have he : ∀ d, { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
          ‖y - z‖ ≤ d ∧ r = |u y - u z| } = ∅ :=
        fun d ↦ by ext r; simp [hWne]
      simp [osc, he]
  have hosc_tend : Tendsto osc (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    refine ⟨η, hη, fun {δ} hδ hlt ↦ ?_⟩
    have hδ_pos : 0 < δ := hδ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hosc_nonneg δ hδ_pos)]
    by_cases hWne : (closure W).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hWne
      have hmem0 : (0 : ℝ) ∈ { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
          ‖y - z‖ ≤ δ ∧ r = |u y - u z| } :=
        ⟨y₀, hy₀, y₀, hy₀, by simp [hδ_pos.le], by simp⟩
      refine (csSup_le ⟨0, hmem0⟩ ?_).trans_lt (half_lt_self hε)
      rintro r ⟨y, hy, z, hz, hyz, rfl⟩
      have hdist : dist y z < η := by
        rw [dist_eq_norm]
        exact hyz.trans_lt (by simpa [Real.dist_eq, abs_of_nonneg hδ_pos.le] using hlt)
      exact (hη_unif y hy z hz hdist).le
    · rw [Set.not_nonempty_iff_eq_empty] at hWne
      have : { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
          ‖y - z‖ ≤ δ ∧ r = |u y - u z| } = ∅ := by
        ext r; simp [hWne]
      dsimp only [osc]
      rw [this, Real.sSup_empty]
      exact hε
  have hC1_nn : 0 ≤ C1 := mollifierFirstDerivConst_nonneg _
  have hL_nn : 0 ≤ L_max := Finset.sum_nonneg fun j' _ ↦ (LX j').coe_nonneg
  have hD_nn : 0 ≤ D_max := Finset.sum_nonneg fun j' _ ↦ hDX0 j'
  have hCconst_nn : 0 ≤ C_const := by positivity
  refine ⟨δ₀, hδ₀, fun δ ↦ C_const * osc δ, fun δ hδ ↦ mul_nonneg hCconst_nn (hosc_nonneg δ hδ),
    fun δ₁ hδ₁ δ₂ hδ₂ h12 ↦ mul_le_mul_of_nonneg_left (hosc_mono hδ₁ hδ₂ h12) hCconst_nn,
    ?_, fun δ hδ x hx ↦ ?_⟩
  · simpa using (tendsto_const_nhds.mul hosc_tend)
  · have hδ_pos : 0 < δ := hδ.1
    have hδ_lt : δ < δ₀ := hδ.2
    have hball_W : Metric.closedBall x δ ⊆ W := fun z hz ↦ hδ₀W <|
      Metric.mem_cthickening_of_dist_le z x δ₀ (closure V) (subset_closure hx)
        ((Metric.mem_closedBall.mp hz).trans hδ_lt.le)
    have hcoord_le : ∀ j : Fin m,
        |classicalXGrad X (mollifyScalar W δ u) x j - mollifyVec W δ g x j| ≤
        osc δ * ((LX j : ℝ) * C1 + DX j) := fun j ↦ by
      rw [friedrichs_commutator_identity hU hX hWU hwg hδ₀W hδ_pos hδ_lt hx j]
      let ρδ : EuclideanSpace ℝ (Fin n) → ℝ := rescaledMollifier normalizedRadialBump δ
      have hρ_cd : ContDiff ℝ (⊤ : ℕ∞) ρδ :=
        contDiff_rescaledMollifier δ contDiff_normalizedRadialBump
      have hρ_cs : HasCompactSupport ρδ := hasCompactSupport_rescaledMollifier hδ_pos
        (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
      have hfd_cont : Continuous (fderiv ℝ ρδ) :=
        (hρ_cd.of_le (by simp)).continuous_fderiv one_ne_zero
      have hfd_cs : HasCompactSupport (fderiv ℝ ρδ) := hρ_cs.fderiv ℝ
      have htsupp_ρ : tsupport ρδ ⊆ Metric.closedBall 0 δ :=
        closure_minimal ((support_rescaledMollifier_subset_ball hδ_pos
          (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)).trans
            Metric.ball_subset_closedBall) Metric.isClosed_closedBall
      have hsupp_fd : tsupport (fderiv ℝ ρδ) ⊆ Metric.closedBall 0 δ :=
        (tsupport_fderiv_subset ℝ).trans htsupp_ρ
      let B : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
        osc δ * ((LX j : ℝ) * δ * ‖fderiv ℝ ρδ y‖ + DX j * ρδ y)
      have hB_int : Integrable B volume := by
        have h1 : Integrable (fun y ↦ ‖fderiv ℝ ρδ y‖) volume :=
          hfd_cont.norm.integrable_of_hasCompactSupport hfd_cs.norm
        have h2 : Integrable ρδ volume :=
          hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
        exact ((h1.const_mul ((LX j : ℝ) * δ)).add (h2.const_mul (DX j))).const_mul (osc δ)
      have hpt_bound : ∀ y : EuclideanSpace ℝ (Fin n),
          ‖(u (x - y) - u x) * (fderiv ℝ ρδ y (X j x - X j (x - y)) +
            ρδ y * ∑ i : Fin n, fderiv ℝ (fun z ↦ X j z i) (x - y)
              (EuclideanSpace.single i 1))‖ ≤ B y := fun y ↦ by
        by_cases hy : y ∈ Metric.closedBall 0 δ
        · have hy_norm : ‖y‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
          have hxyW : x - y ∈ closure W := subset_closure (hball_W (by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hy_norm))
          have hxW : x ∈ closure W := subset_closure (hVW.closure_subset (subset_closure hx))
          have hu_osc : |u (x - y) - u x| ≤ osc δ := by
            have hBu : ∃ C, ∀ r ∈ { r : ℝ | ∃ y ∈ closure W, ∃ z ∈ closure W,
                ‖y - z‖ ≤ δ ∧ r = |u y - u z| }, r ≤ C := by
              obtain ⟨Bu, hBu⟩ := hK_c.exists_bound_of_continuousOn (hu.mono hWU.closure_subset)
              exact ⟨2 * Bu, fun r ⟨y', hy', z', hz', _, hr⟩ ↦ by
                rw [hr]; calc |u y' - u z'| ≤ ‖u y'‖ + ‖u z'‖ := abs_sub _ _
                  _ ≤ Bu + Bu := add_le_add (hBu y' hy') (hBu z' hz')
                  _ = 2 * Bu := by ring⟩
            exact le_csSup hBu ⟨x - y, hxyW, x, hxW, by simpa [norm_neg] using hy_norm, rfl⟩
          have hX_diff : ‖X j x - X j (x - y)‖ ≤ (LX j : ℝ) * δ := by
            refine (hLX j x hxW (x - y) hxyW).trans ?_
            exact mul_le_mul_of_nonneg_left (by simpa [sub_sub_cancel] using hy_norm)
              (LX j).coe_nonneg
          have hdiv_le : |∑ i : Fin n, fderiv ℝ (fun z ↦ X j z i) (x - y)
              (EuclideanSpace.single i 1)| ≤ DX j := hDX j (x - y) hxyW
          have hkern_le : ‖fderiv ℝ ρδ y (X j x - X j (x - y)) +
              ρδ y * ∑ i : Fin n, fderiv ℝ (fun z ↦ X j z i) (x - y)
                (EuclideanSpace.single i 1)‖ ≤
              (LX j : ℝ) * δ * ‖fderiv ℝ ρδ y‖ + DX j * ρδ y := by
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · refine ((fderiv ℝ ρδ y).le_opNorm _).trans ?_
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right hX_diff (norm_nonneg _)
            · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
                (rescaled_normalizedRadialBump_nonneg hδ_pos.le y)]
              have hm : ρδ y * |∑ i : Fin n, fderiv ℝ (fun z ↦ X j z i) (x - y)
                  (EuclideanSpace.single i 1)| ≤ ρδ y * DX j :=
                mul_le_mul_of_nonneg_left hdiv_le
                  (rescaled_normalizedRadialBump_nonneg hδ_pos.le y)
              linarith
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul hu_osc hkern_le (norm_nonneg _) (hosc_nonneg δ hδ_pos)
        · have hnot_fd : y ∉ tsupport (fderiv ℝ ρδ) := fun hm ↦ hy (hsupp_fd hm)
          rw [Metric.mem_closedBall, dist_zero_right] at hy; push Not at hy
          have hρ0 : ρδ y = 0 := rescaled_normalizedRadialBump_eq_zero hδ_pos hy.le
          have hfd0 : fderiv ℝ ρδ y = 0 := image_eq_zero_of_notMem_tsupport hnot_fd
          simp [B, hρ0, hfd0]
      have hB_int_val : ∫ y : EuclideanSpace ℝ (Fin n), B y =
          osc δ * ((LX j : ℝ) * C1 + DX j) := by
        simp only [B, integral_const_mul]
        have h1 : Integrable (fun y ↦ ‖fderiv ℝ ρδ y‖) volume :=
          hfd_cont.norm.integrable_of_hasCompactSupport hfd_cs.norm
        have h2 : Integrable ρδ volume :=
          hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
        rw [integral_add (h1.const_mul ((LX j : ℝ) * δ)) (h2.const_mul (DX j)),
          integral_const_mul, integral_const_mul,
          fderiv_rescaled_normalizedRadialBump_bound δ hδ_pos,
          integral_rescaled_normalizedRadialBump hδ_pos]
        congr 1
        have hne : δ ≠ 0 := hδ_pos.ne'
        calc (LX j : ℝ) * δ * (δ⁻¹ * mollifierFirstDerivConst normalizedRadialBump) + DX j * 1
            = (LX j : ℝ) * (δ * δ⁻¹) * mollifierFirstDerivConst normalizedRadialBump + DX j := by
              ring
          _ = (LX j : ℝ) * C1 + DX j := by
              rw [mul_inv_cancel₀ hne, mul_one]
      exact (norm_integral_le_of_norm_le hB_int (Eventually.of_forall hpt_bound)).trans_eq
        hB_int_val
    rw [EuclideanSpace.norm_eq]
    have hsq_le : ∑ j : Fin m,
        ‖(classicalXGrad X (mollifyScalar W δ u) x - mollifyVec W δ g x) j‖ ^ 2 ≤
        m * ((osc δ * (L_max * C1 + D_max)) ^ 2) := by
      have hcoord_le' : ∀ j : Fin m,
          ‖(classicalXGrad X (mollifyScalar W δ u) x - mollifyVec W δ g x) j‖ ≤
          osc δ * (L_max * C1 + D_max) := fun j ↦ by
        rw [PiLp.sub_apply, Real.norm_eq_abs]
        refine (hcoord_le j).trans ?_
        have hL_le : (LX j : ℝ) ≤ L_max :=
          Finset.single_le_sum (fun j' _ ↦ (LX j').coe_nonneg) (Finset.mem_univ j)
        have hD_le : DX j ≤ D_max :=
          Finset.single_le_sum (fun j' _ ↦ hDX0 j') (Finset.mem_univ j)
        have hosc_nn : 0 ≤ osc δ := hosc_nonneg δ hδ_pos
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hL_le hC1_nn) hD_le) hosc_nn
      have hnonneg_rhs : 0 ≤ osc δ * (L_max * C1 + D_max) :=
        mul_nonneg (hosc_nonneg δ hδ_pos) (by positivity)
      calc ∑ j : Fin m, ‖(classicalXGrad X (mollifyScalar W δ u) x - mollifyVec W δ g x) j‖ ^ 2
          ≤ ∑ _j : Fin m, (osc δ * (L_max * C1 + D_max)) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ sq_le_sq'
              (by linarith [norm_nonneg ((classicalXGrad X (mollifyScalar W δ u) x -
                mollifyVec W δ g x) j), hnonneg_rhs]) (hcoord_le' j)
        _ = m * ((osc δ * (L_max * C1 + D_max)) ^ 2) := by simp
    have hprod_nn : 0 ≤ osc δ * (L_max * C1 + D_max) := by
      refine mul_nonneg (hosc_nonneg δ hδ_pos) (by positivity)
    calc Real.sqrt (∑ j : Fin m,
          ‖(classicalXGrad X (mollifyScalar W δ u) x - mollifyVec W δ g x) j‖ ^ 2)
        ≤ Real.sqrt (m * ((osc δ * (L_max * C1 + D_max)) ^ 2)) :=
          Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt m * (osc δ * (L_max * C1 + D_max)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hprod_nn]
      _ = C_const * osc δ := by ring

end Mollification

end Papers.arxiv_2202_14008
