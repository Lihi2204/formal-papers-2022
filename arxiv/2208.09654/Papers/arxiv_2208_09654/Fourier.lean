module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "Integral transforms characterized by convolution", arXiv:2208.09654 (v1),
https://arxiv.org/abs/2208.09654. Original paper copyright (c) 2022 Mateusz Krukowski, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import PaperLib.Analysis.Fourier.PontryaginTopology
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.Algebra.Group.SigmaCompact

/-!
# Convolution Characterization of the Fourier Transform on Locally Compact Abelian Groups

This module formalizes the Fourier transform, Fourier convolution, shift operators, and the
characterization of bounded linear operators $T : L^1(G) \to \ell^\infty(\widehat{G})$ satisfying
the convolution property $T(f \star_{\mathcal{F}} g) = T(f) T(g)$ on any locally compact abelian
group $G$ equipped with a regular Haar measure $\mu$ (without requiring second countability of $G$
or a dual Haar measure).

## Main declarations

* `Papers.arxiv_2208_09654.lcaShift`: the shift operator $L_z f(u) = f(u - z)$ on
  $L^1(G, \mu; \mathbb{C})$ as a linear isometric equivalence, with strong continuity
  (`Papers.arxiv_2208_09654.continuous_lcaShift`).
* `Papers.arxiv_2208_09654.fourierConv`: the Fourier convolution $f \star_{\mathcal{F}} g$ on
  $L^1(G, \mu; \mathbb{C})$, together with its $L^1$-valued Bochner integral representation
  (`Papers.arxiv_2208_09654.fourierConv_eq_integral_lcaShift`) and almost-everywhere agreement
  with the pointwise integral $\int_G f(u) g(x - u)\,d\mu(u)$
  (`Papers.arxiv_2208_09654.fourierConv_toL1_ae_eq`,
  `Papers.arxiv_2208_09654.fourierConv_ae_eq`).
* `Papers.arxiv_2208_09654.lcaFourierEval`, `Papers.arxiv_2208_09654.lcaFourierTransform`,
  `Papers.arxiv_2208_09654.lcaFourierTransformLpTop`,
  `Papers.arxiv_2208_09654.lcaFourierEvalWithZero`: the $L^1$ Fourier transform into
  $C_0(\widehat{G})$ and $\ell^\infty(\widehat{G})$, its extension to $\widehat{G} \cup \{0\}$, and
  the convolution property (`Papers.arxiv_2208_09654.lcaFourierTransform_fourierConv`).
* `Papers.arxiv_2208_09654.fourierConv_lcaShift`: the shift-convolution identity
  $L_x g \star_{\mathcal{F}} L_y g = g \star_{\mathcal{F}} L_{x + y} g$.
* `Papers.arxiv_2208_09654.exists_char_of_fourierConv_hom`,
  `Papers.arxiv_2208_09654.characterization_of_fourierTransform`: characterization of nonzero
  multiplicative linear functionals and of bounded convolution-preserving operators
  $L^1(G) \to \ell^\infty(\widehat{G})$ as pullbacks of the Fourier transform along a map
  $\theta : \widehat{G} \to \widehat{G} \cup \{0\}$.
* `Papers.arxiv_2208_09654.real_lcaFourierTransformLpTop_indicator_Ioo_apply_one`,
  `Papers.arxiv_2208_09654.exists_theta_real_lcaFourierTransformLpTop`: concrete non-vacuity
  witnesses on $\mathbb{R}$ with Lebesgue measure.

## Source correspondence

Anchored to `main.tex` (`arXiv:2208.09654v1`, Section 1 and the
first half of Section 2, lines 89–208):

* `\label{Fouriertransform}`: `Papers.arxiv_2208_09654.lcaFourierEval`,
  `Papers.arxiv_2208_09654.lcaFourierTransform`,
  `Papers.arxiv_2208_09654.lcaFourierTransformLpTop`
* `\label{Fourierconvolution}`: `Papers.arxiv_2208_09654.fourierConv`,
  `Papers.arxiv_2208_09654.fourierConv_toL1_ae_eq`,
  `Papers.arxiv_2208_09654.fourierConv_ae_eq`,
  `Papers.arxiv_2208_09654.lcaFourierTransform_fourierConv`
* `\label{shiftoperators}`: `Papers.arxiv_2208_09654.lcaShift`,
  `Papers.arxiv_2208_09654.fourierConv_lcaShift`
* `\label{characterizationofFouriertransform}`,
  `\label{boundednessofchi}`: `Papers.arxiv_2208_09654.lcaFourierEvalWithZero`,
  `Papers.arxiv_2208_09654.exists_char_of_fourierConv_hom`,
  `Papers.arxiv_2208_09654.characterization_of_fourierTransform`
  (note that $L^\infty(\widehat{G})$ in the source statement is formalized as the space of bounded
  functions `lp (fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) ∞`, supporting the pointwise
  evaluation $T(f)(\phi)$ used in the proof without introducing a dual Haar measure).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2208_09654

open Filter Function MeasureTheory Set Topology
open scoped ENNReal BoundedContinuousFunction Pointwise ZeroAtInfty Real

section Shift

section AddGroup

variable {G : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]

/-- The shift operator $L_z f(u) = f(u - z)$ on $L^1(G, \mu; \mathbb{C})$ for a right-invariant
measure $\mu$, bundled as a $\mathbb{C}$-linear isometric equivalence. -/
def lcaShift (μ : Measure G) [μ.IsAddRightInvariant] (z : G) :
    Lp ℂ 1 μ ≃ₗᵢ[ℂ] Lp ℂ 1 μ :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right μ (-z))
    (measurePreserving_add_right μ z)
    (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp))

/-- Definitional unfolding of `lcaShift`. -/
theorem lcaShift_def (μ : Measure G) [μ.IsAddRightInvariant] (z : G) :
    lcaShift μ z =
      Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right μ (-z))
        (measurePreserving_add_right μ z)
        (Filter.EventuallyEq.of_eq (funext fun x ↦ by simp)) :=
  rfl

/-- Application formula for `lcaShift` as precomposition with right subtraction of `z`. -/
theorem lcaShift_apply (μ : Measure G) [μ.IsAddRightInvariant] (z : G) (f : Lp ℂ 1 μ) :
    lcaShift μ z f =
      Lp.compMeasurePreserving (· + -z) (measurePreserving_add_right μ (-z)) f := by
  rw [lcaShift_def, Lp.compMeasurePreservingₗᵢEquiv_apply]

/-- Almost-everywhere pointwise formula `lcaShift μ z f =ᵐ[μ] fun u ↦ f (u - z)`. -/
theorem coeFn_lcaShift (μ : Measure G) [μ.IsAddRightInvariant] (z : G) (f : Lp ℂ 1 μ) :
    lcaShift μ z f =ᵐ[μ] fun u ↦ f (u - z) := by
  rw [lcaShift_def]
  simpa only [sub_eq_add_neg, Function.comp_def] using
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right μ (-z))
      (measurePreserving_add_right μ z) _ f

/-- Shifting by zero is the identity on $L^1(G, \mu; \mathbb{C})$. -/
@[simp, grind =]
theorem lcaShift_zero (μ : Measure G) [μ.IsAddRightInvariant] (f : Lp ℂ 1 μ) :
    lcaShift μ 0 f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lcaShift μ 0 f] with u hu
  simpa using hu

private theorem lcaShift_neg_cancel (μ : Measure G) [μ.IsAddRightInvariant] (z : G)
    (f : Lp ℂ 1 μ) : lcaShift μ z (lcaShift μ (-z) f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lcaShift μ z (lcaShift μ (-z) f),
    (measurePreserving_add_right μ (-z)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_lcaShift μ (-z) f)] with u hu₁ hu₂
  simp only [Function.comp_apply, ← sub_eq_add_neg] at hu₂
  rw [hu₁, hu₂, sub_neg_eq_add, sub_add_cancel]

/-- The inverse of `lcaShift μ z` is `lcaShift μ (-z)`. -/
@[simp, grind =]
theorem lcaShift_symm (μ : Measure G) [μ.IsAddRightInvariant] (z : G) :
    (lcaShift μ z).symm = lcaShift μ (-z) :=
  LinearIsometryEquiv.ext fun f ↦ (LinearIsometryEquiv.symm_apply_eq _).2
    (lcaShift_neg_cancel μ z f).symm

/-- Shifting preserves the $L^1$ norm. -/
theorem norm_lcaShift (μ : Measure G) [μ.IsAddRightInvariant] (z : G) (f : Lp ℂ 1 μ) :
    ‖lcaShift μ z f‖ = ‖f‖ :=
  (lcaShift μ z).norm_map f

/-- Shifting preserves the integral on $L^1(G, \mu; \mathbb{C})$. -/
@[simp]
theorem integral_lcaShift (μ : Measure G) [μ.IsAddRightInvariant] (z : G) (f : Lp ℂ 1 μ) :
    ∫ u, lcaShift μ z f u ∂μ = ∫ u, f u ∂μ := by
  rw [integral_congr_ae (coeFn_lcaShift μ z f)]
  simpa only [sub_eq_add_neg] using integral_add_right_eq_self (f : G → ℂ) (-z)

end AddGroup

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]

/-- Shifts compose additively on an abelian group: `L_{x + y} f = L_x (L_y f)`. -/
theorem lcaShift_add (μ : Measure G) [μ.IsAddRightInvariant] (x y : G) (f : Lp ℂ 1 μ) :
    lcaShift μ (x + y) f = lcaShift μ x (lcaShift μ y f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lcaShift μ (x + y) f, coeFn_lcaShift μ x (lcaShift μ y f),
    (measurePreserving_add_right μ (-x)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_lcaShift μ y f)] with u hu hxy hy
  simp only [Function.comp_apply, ← sub_eq_add_neg] at hy
  rw [hu, hxy, hy, sub_sub, add_comm x y]

end AddCommGroup

section Continuity

variable {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Strong continuity of shifts on $L^1(G, \mu; \mathbb{C})$: the orbit map `z ↦ lcaShift μ z f`
is continuous for every `f : Lp ℂ 1 μ` without requiring second countability of `G`. -/
theorem continuous_lcaShift (μ : Measure G) [μ.IsAddRightInvariant]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] (f : Lp ℂ 1 μ) :
    Continuous fun z : G ↦ lcaShift μ z f := by
  have hcont : Continuous fun z : G ↦
      Lp.compMeasurePreserving (· + z) (measurePreserving_add_right μ z) f :=
    Lp.continuous_compMeasurePreserving_add_right ENNReal.one_ne_top f
  have heq : (fun z : G ↦ lcaShift μ z f) =
      (fun z : G ↦ Lp.compMeasurePreserving (· + z) (measurePreserving_add_right μ z) f) ∘
        Neg.neg :=
    funext fun z ↦ lcaShift_apply μ z f
  rw [heq]
  exact hcont.comp continuous_neg

end Continuity

end Shift

section Convolution

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [LocallyCompactSpace G] in
/-- Integrability of the $L^1$-valued shift integrand `u ↦ f u • lcaShift μ u g` for any
integrable `f : G → ℂ` and `g : Lp ℂ 1 μ`. -/
theorem integrable_smul_lcaShift (μ : Measure G) [μ.IsAddRightInvariant]
    [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ] {f : G → ℂ} (hf : Integrable f μ)
    (g : Lp ℂ 1 μ) :
    Integrable (fun u ↦ f u • lcaShift μ u g) μ := by
  refine (hf.norm.mul_const ‖g‖).mono'
    (hf.aefinStronglyMeasurable.aestronglyMeasurable_smul (continuous_lcaShift μ g))
    (.of_forall fun u ↦ ?_)
  rw [norm_smul, norm_lcaShift]

/-- **Fourier convolution** on $L^1(G, \mu; \mathbb{C})$, defined as the continuous bilinear map
sending `(f, g)` to the $L^1$-valued Bochner integral `∫ u, f u • lcaShift μ u g ∂μ`. -/
def fourierConv (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] :
    Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun (f g : Lp ℂ 1 μ) ↦ ∫ u, f u • lcaShift μ u g ∂μ)
      (fun f₁ f₂ g ↦ by
        rw [← integral_add (integrable_smul_lcaShift μ (L1.integrable_coeFn f₁) g)
          (integrable_smul_lcaShift μ (L1.integrable_coeFn f₂) g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with u hu
        rw [hu, Pi.add_apply, add_smul])
      (fun c f g ↦ by
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with u hu
        rw [hu, Pi.smul_apply, smul_eq_mul, mul_smul])
      (fun f g₁ g₂ ↦ by
        rw [← integral_add (integrable_smul_lcaShift μ (L1.integrable_coeFn f) g₁)
          (integrable_smul_lcaShift μ (L1.integrable_coeFn f) g₂)]
        simp_rw [map_add, smul_add])
      (fun c f g ↦ by
        rw [← integral_smul]
        simp_rw [map_smul, smul_comm c]))
    1 fun f g ↦ by
      rw [one_mul, L1.norm_eq_integral_norm (f := f), ← integral_mul_const]
      refine norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.mul_const _)
        (.of_forall fun u ↦ ?_)
      rw [norm_smul, norm_lcaShift]

/-- Definitional unfolding of `fourierConv`. -/
theorem fourierConv_def (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] (f : Lp ℂ 1 μ) :
    fourierConv μ f =
      (LinearMap.mkContinuous₂
        (LinearMap.mk₂ ℂ (fun (f g : Lp ℂ 1 μ) ↦ ∫ u, f u • lcaShift μ u g ∂μ)
          (fun f₁ f₂ g ↦ by
            rw [← integral_add (integrable_smul_lcaShift μ (L1.integrable_coeFn f₁) g)
              (integrable_smul_lcaShift μ (L1.integrable_coeFn f₂) g)]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add f₁ f₂] with u hu
            rw [hu, Pi.add_apply, add_smul])
          (fun c f g ↦ by
            rw [← integral_smul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c f] with u hu
            rw [hu, Pi.smul_apply, smul_eq_mul, mul_smul])
          (fun f g₁ g₂ ↦ by
            rw [← integral_add (integrable_smul_lcaShift μ (L1.integrable_coeFn f) g₁)
              (integrable_smul_lcaShift μ (L1.integrable_coeFn f) g₂)]
            simp_rw [map_add, smul_add])
          (fun c f g ↦ by
            rw [← integral_smul]
            simp_rw [map_smul, smul_comm c]))
        1 (fun f g ↦ by
          rw [one_mul, L1.norm_eq_integral_norm (f := f), ← integral_mul_const]
          refine norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.mul_const _)
            (.of_forall fun u ↦ ?_)
          rw [norm_smul, norm_lcaShift])) f :=
  rfl

/-- Evaluation formula for `fourierConv` as an $L^1$-valued Bochner integral of shifts. -/
@[simp, grind =]
theorem fourierConv_apply (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] (f g : Lp ℂ 1 μ) :
    fourierConv μ f g = ∫ u, f u • lcaShift μ u g ∂μ :=
  rfl

/-- The Fourier convolution `fourierConv μ f g` equals the $L^1$-valued Bochner integral
`∫ u, f u • lcaShift μ u g ∂μ`. -/
theorem fourierConv_eq_integral_lcaShift (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (f g : Lp ℂ 1 μ) :
    fourierConv μ f g = ∫ u, f u • lcaShift μ u g ∂μ :=
  rfl

/-- Norm bound (Young's inequality) for Fourier convolution: `‖fourierConv μ f g‖ ≤ ‖f‖ * ‖g‖`. -/
theorem norm_fourierConv_apply_le (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (f g : Lp ℂ 1 μ) :
    ‖fourierConv μ f g‖ ≤ ‖f‖ * ‖g‖ := by
  calc ‖fourierConv μ f g‖
      ≤ ‖fourierConv μ‖ * ‖f‖ * ‖g‖ := (fourierConv μ).le_opNorm₂ f g
    _ ≤ 1 * ‖f‖ * ‖g‖ := by
        gcongr
        exact LinearMap.mkContinuous₂_norm_le _ zero_le_one _
    _ = ‖f‖ * ‖g‖ := by rw [one_mul]

private def setIntegralFunctional (μ : Measure G) (s : Set G) : Lp ℂ 1 μ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ x in s, h x ∂μ
      map_add' := fun h₁ h₂ ↦ by
        rw [← integral_add (L1.integrable_coeFn h₁).integrableOn
          (L1.integrable_coeFn h₂).integrableOn]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [Lp.coeFn_add h₁ h₂] with x hx
        rw [hx, Pi.add_apply]
      map_smul' := fun c h ↦ by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [Lp.coeFn_smul c h] with x hx
        rw [hx, Pi.smul_apply] }
    1 fun h ↦ by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_le_integral (L1.integrable_coeFn h).norm (.of_forall fun _ ↦ norm_nonneg _))

/-- For compactly supported continuous functions `f` and `g`, `fourierConv` agrees almost
everywhere with the pointwise convolution integral `fun x ↦ ∫ u, f u * g (x - u) ∂μ`, without
requiring σ-finiteness of `μ` or second countability of `G`. -/
theorem fourierConv_toL1_ae_eq (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    {f g : G → ℂ} (hfc : Continuous f) (hfs : HasCompactSupport f)
    (hgc : Continuous g) (hgs : HasCompactSupport g) :
    fourierConv μ ((hfc.integrable_of_hasCompactSupport hfs).toL1 f)
        ((hgc.integrable_of_hasCompactSupport hgs).toL1 g) =ᵐ[μ]
      fun x ↦ ∫ u, f u * g (x - u) ∂μ := by
  have hfi := hfc.integrable_of_hasCompactSupport (μ := μ) hfs
  have hgi := hgc.integrable_of_hasCompactSupport (μ := μ) hgs
  let F : G → G → ℂ := fun x u ↦ f u * g (x - u)
  have hFc : Continuous (uncurry F) :=
    (hfc.comp continuous_snd).mul (hgc.comp (continuous_fst.sub continuous_snd))
  have hFsupp (x u : G) (hxu : F x u ≠ 0) : u ∈ tsupport f ∧ x - u ∈ tsupport g :=
    ⟨subset_tsupport _ (left_ne_zero_of_mul hxu), subset_tsupport _ (right_ne_zero_of_mul hxu)⟩
  have hsum_comp : IsCompact (tsupport g + tsupport f) := IsCompact.add hgs hfs
  have hFs : HasCompactSupport (uncurry F) := by
    refine (hsum_comp.prod hfs).closure_of_subset fun p hp ↦ ?_
    obtain ⟨hu, hxu⟩ := hFsupp p.1 p.2 hp
    exact ⟨⟨p.1 - p.2, hxu, p.2, hu, sub_add_cancel p.1 p.2⟩, hu⟩
  have hFs_x : HasCompactSupport (fun x ↦ ∫ u, F x u ∂μ) := by
    refine hsum_comp.closure_of_subset fun x hx ↦ ?_
    by_contra hmem
    refine hx (integral_eq_zero_of_ae (.of_forall fun u ↦ ?_))
    by_contra hne
    obtain ⟨hu, hxu⟩ := hFsupp x u hne
    exact hmem ⟨x - u, hxu, u, hu, sub_add_cancel x u⟩
  have hint : Integrable (fun x ↦ ∫ u, F x u ∂μ) μ := by
    have hcont_int : Continuous fun x ↦ ∫ u, F x u ∂μ :=
      TauCeti.continuous_integral_of_compact_support μ hfs hFc fun x u hxu ↦ (hFsupp x u hxu).1
    exact hcont_int.integrable_of_hasCompactSupport hFs_x
  refine (L1.integrable_coeFn _).ae_eq_of_forall_setIntegral_eq _ _ hint fun s _ _ ↦ ?_
  let T := setIntegralFunctional μ s
  have hT (u : Lp ℂ 1 μ) : T u = ∫ x in s, u x ∂μ := rfl
  have hshift (u : G) : ∫ x in s, lcaShift μ u (hgi.toL1 g) x ∂μ = ∫ x in s, g (x - u) ∂μ := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [coeFn_lcaShift μ u (hgi.toL1 g),
      (measurePreserving_sub_right μ u).quasiMeasurePreserving.ae hgi.coeFn_toL1] with x hx₁ hx₂
    exact hx₁.trans hx₂
  rw [← hT, fourierConv_eq_integral_lcaShift,
    ← T.integral_comp_comm (integrable_smul_lcaShift μ (L1.integrable_coeFn (hfi.toL1 f)) _)]
  have hL : ∫ u, T (hfi.toL1 f u • lcaShift μ u (hgi.toL1 g)) ∂μ =
      ∫ u, f u * ∫ x in s, g (x - u) ∂μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hfi.coeFn_toL1] with u hu
    rw [map_smul, hT, hshift, smul_eq_mul, hu]
  rw [hL]
  simp_rw [← integral_const_mul]
  exact integral_integral_swap_of_hasCompactSupport (f := fun u x ↦ F x u) (μ := μ)
    (ν := μ.restrict s) (hFc.comp continuous_swap)
    (hFs.comp_homeomorph (Homeomorph.prodComm G G))

private theorem countable_of_pairwiseDisjoint_measure_pos {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {S : ι → Set α} (hSm : ∀ i, MeasurableSet (S i))
    (hdisj : Pairwise (Disjoint on S)) (hpos : ∀ i, 0 < μ (S i)) : Countable ι := by
  have hsub : ∀ i : ι, ∃ (n k : ℕ), k ≠ 0 ∧ (k : ℝ≥0∞)⁻¹ < sfiniteSeq μ n (S i) := by
    intro i
    have hsum_ne : ∑' n, sfiniteSeq μ n (S i) ≠ 0 := by
      simpa only [← Measure.sum_apply _ (hSm i), sum_sfiniteSeq] using (hpos i).ne'
    have hex : ∃ n, sfiniteSeq μ n (S i) ≠ 0 := by
      by_contra! h
      exact hsum_ne (by simp [h])
    obtain ⟨n, hn⟩ := hex
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hn
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
    exact ⟨n, k, hk0, hk⟩
  choose n k hk0 hk using hsub
  have hfin (n₀ k₀ : ℕ) : {i : ι | n i = n₀ ∧ k i = k₀}.Finite := by
    by_contra hinf
    rcases eq_or_ne k₀ 0 with rfl | hk₀
    · obtain ⟨i, -, hi⟩ := Set.Infinite.nonempty (by exact hinf)
      exact hk0 i hi
    have hlt : sfiniteSeq μ n₀ Set.univ < ⊤ := measure_lt_top (sfiniteSeq μ n₀) Set.univ
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt
      ((ENNReal.mul_lt_top hlt ENNReal.coe_lt_top).ne :
        (sfiniteSeq μ n₀ Set.univ * (k₀ : ℝ≥0∞) ≠ ⊤))
    obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq (by exact hinf) N
    have hsum_le : (N : ℝ≥0∞) * (k₀ : ℝ≥0∞)⁻¹ ≤ sfiniteSeq μ n₀ Set.univ := by
      calc (N : ℝ≥0∞) * (k₀ : ℝ≥0∞)⁻¹
          = ∑ _ ∈ t, (k₀ : ℝ≥0∞)⁻¹ := by simp [ht_card]
        _ ≤ ∑ i ∈ t, sfiniteSeq μ n₀ (S i) := Finset.sum_le_sum fun i hi ↦ by
            obtain ⟨rfl, rfl⟩ := ht_sub hi
            exact (hk i).le
        _ = sfiniteSeq μ n₀ (⋃ i ∈ t, S i) :=
            (measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) fun i _ ↦ hSm i).symm
        _ ≤ sfiniteSeq μ n₀ Set.univ := measure_mono (Set.subset_univ _)
    have hmul : ((N : ℝ≥0∞) * (k₀ : ℝ≥0∞)⁻¹) * k₀ ≤ sfiniteSeq μ n₀ Set.univ * k₀ := by
      gcongr
    rw [mul_assoc, ENNReal.inv_mul_cancel (by simp [hk₀]) (by simp), mul_one] at hmul
    exact hN.not_ge hmul
  have huniv : (Set.univ : Set ι) = ⋃ p : ℕ × ℕ, {i : ι | n i = p.1 ∧ k i = p.2} := by
    ext i
    simp
  rw [← Set.countable_univ_iff, huniv]
  exact Set.countable_iUnion fun p ↦ (hfin p.1 p.2).countable

omit [IsTopologicalAddGroup G] [BorelSpace G] in
private theorem sigmaCompactSpace_of_sfinite_addHaar [ContinuousAdd G] [ContinuousNeg G]
    [OpensMeasurableSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] [SFinite μ] :
    SigmaCompactSpace G := by
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (0 : G)
  let H : AddSubgroup G := AddSubgroup.closure K
  have hH_open : IsOpen (H : Set G) :=
    H.isOpen_of_mem_nhds (Filter.mem_of_superset hK0 AddSubgroup.subset_closure)
  have hH_sigma : IsSigmaCompact (H : Set G) := hK.isSigmaCompact.addSubgroupClosure
  let S : G ⧸ H → Set G := fun q ↦ QuotientAddGroup.mk ⁻¹' {q}
  have hq (q : G ⧸ H) : S q = (q.out + ·) '' (H : Set G) := by
    ext x
    simp only [S, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro hx
      refine ⟨-q.out + x, ?_, by simp⟩
      have hrel : (QuotientAddGroup.mk x : G ⧸ H) = QuotientAddGroup.mk q.out :=
        hx.trans (Quotient.out_eq' q).symm
      rw [QuotientAddGroup.eq] at hrel
      simpa [add_comm] using H.neg_mem hrel
    · rintro ⟨h, hh, rfl⟩
      have hmk : (QuotientAddGroup.mk (q.out + h) : G ⧸ H) = QuotientAddGroup.mk q.out := by
        rw [QuotientAddGroup.eq]
        simpa [neg_add_rev] using H.neg_mem hh
      exact hmk.trans (Quotient.out_eq' q)
  have hS_open (q : G ⧸ H) : IsOpen (S q) := by
    rw [hq q]
    exact (Homeomorph.addLeft q.out).isOpenMap _ hH_open
  have hSm (q : G ⧸ H) : MeasurableSet (S q) := (hS_open q).measurableSet
  have hS_ne (q : G ⧸ H) : (S q).Nonempty := ⟨q.out, Quotient.out_eq' q⟩
  have hdisj : Pairwise (Disjoint on S) := fun q₁ q₂ hne ↦
    Set.disjoint_left.2 fun x hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  have hpos (q : G ⧸ H) : 0 < μ (S q) := (hS_open q).measure_pos μ (hS_ne q)
  have : Countable (G ⧸ H) :=
    countable_of_pairwiseDisjoint_measure_pos μ hSm hdisj hpos
  have huniv : (Set.univ : Set G) = ⋃ q : G ⧸ H, (q.out + ·) '' (H : Set G) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff, ← hq]
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  rw [← isSigmaCompact_univ_iff, huniv]
  exact isSigmaCompact_iUnion _ fun q ↦ hH_sigma.image (continuous_const_add q.out)

private theorem measurable_prod_of_sigmaCompact_r1 {X Y E : Type*}
    [TopologicalSpace X] [SigmaCompactSpace X]
    [TopologicalSpace Y] [SigmaCompactSpace Y] [R1Space Y]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {f : X × Y → E} (hf : Continuous f) : Measurable f := by
  obtain ⟨K, hK, hcover⟩ := isSigmaCompact_univ (X := Y)
  let C : ℕ → Set Y := fun n ↦ closure (K n)
  have hCc (n : ℕ) : IsCompact (C n) := (hK n).closure
  have hCcl (n : ℕ) : IsClosed (C n) := isClosed_closure
  have hlocal (n : ℕ) : Measurable (fun p : X × C n ↦ f (p.1, p.2)) := by
    have := isCompact_iff_compactSpace.1 (hCc n)
    exact Continuous.measurable_prod_of_sigmaCompact_of_compact
      (hf.comp (continuous_id.prodMap continuous_subtype_val))
  intro s hs
  have heq : f ⁻¹' s = ⋃ n : ℕ,
      (fun p : X × C n ↦ (p.1, (p.2 : Y))) ''
        ((fun p : X × C n ↦ f (p.1, p.2)) ⁻¹' s) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Prod.exists]
    constructor
    · intro hp
      have hpK : p.2 ∈ ⋃ n, K n := hcover.symm ▸ Set.mem_univ p.2
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hpK
      exact ⟨n, p.1, ⟨p.2, subset_closure hn⟩, hp, rfl⟩
    · rintro ⟨n, x, y, hp, rfl⟩
      exact hp
  rw [heq]
  exact MeasurableSet.iUnion fun n ↦
    (MeasurableEmbedding.id.prodMap
      (MeasurableEmbedding.subtype_coe (hCcl n).measurableSet)).measurableSet_image'
        (hlocal n hs)

private theorem measurable_pointwiseLimit {α : Type*} [MeasurableSpace α]
    (fn : ℕ → α → ℂ) (hfn : ∀ n, Measurable (fn n)) (g : α → ℂ)
    (hg_conv : ∀ x, (∃ l : ℂ, Tendsto (fun n ↦ fn n x) atTop (𝓝 l)) →
      Tendsto (fun n ↦ fn n x) atTop (𝓝 (g x)))
    (hg_zero : ∀ x, (¬ ∃ l : ℂ, Tendsto (fun n ↦ fn n x) atTop (𝓝 l)) → g x = 0) :
    Measurable g := by
  let S : Set α := {x | ∃ l : ℂ, Tendsto (fun n ↦ fn n x) atTop (𝓝 l)}
  have hSeq : S = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N,
      {x | dist (fn m x) (fn n x) < 1 / (k + 1 : ℝ)} := by
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    have hiff : (∃ l : ℂ, Tendsto (fun n ↦ fn n x) atTop (𝓝 l)) ↔
        CauchySeq (fun n ↦ fn n x) :=
      ⟨fun ⟨_, h⟩ ↦ h.cauchySeq, fun h ↦ cauchySeq_tendsto_of_complete h⟩
    rw [hiff, Metric.cauchySeq_iff]
    constructor
    · intro h k
      exact h (1 / (k + 1 : ℝ)) (by positivity)
    · intro h ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h k
      exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans hk⟩
  have hSm : MeasurableSet S := by
    rw [hSeq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_lt ((hfn m).dist (hfn n)) measurable_const
  refine measurable_of_tendsto_metrizable (fun n ↦ (hfn n).indicator hSm)
    (tendsto_pi_nhds.2 fun x ↦ ?_)
  by_cases hx : x ∈ S
  · simp_rw [Set.indicator_of_mem hx]
    exact hg_conv x hx
  · simp_rw [Set.indicator_of_notMem hx]
    rw [hg_zero x hx]
    exact tendsto_const_nhds

private theorem exists_seq_continuous_hasCompactSupport_tendsto_ae (μ : Measure G)
    [μ.Regular] (h : Lp ℂ 1 μ) :
    ∃ fn : ℕ → G → ℂ, (∀ n, Continuous (fn n)) ∧ (∀ n, HasCompactSupport (fn n)) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ fn n x) atTop (𝓝 (h x)) := by
  have hdense := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) ENNReal.one_ne_top
  have hstep : ∀ n : ℕ, ∃ u : Lp ℂ 1 μ, dist u h < 1 / (n + 1 : ℝ) ∧
      ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧ u =ᵐ[μ] f := fun n ↦
    Metric.dense_iff.1 hdense h (1 / (n + 1 : ℝ)) (by positivity)
  choose u hu_dist f₀ hf₀_cont hf₀_supp hu_ae using hstep
  have hu_tend : Tendsto u atTop (𝓝 h) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hu_dist n).trans_le (le_trans ?_ hN.le)⟩
    gcongr
  have hm : TendstoInMeasure μ (fun n ↦ f₀ n) atTop h :=
    (tendstoInMeasure_of_tendsto_Lp hu_tend).congr (fun n ↦ hu_ae n) .rfl
  obtain ⟨φ, -, hφ⟩ := hm.exists_seq_tendsto_ae
  exact ⟨fun n ↦ f₀ (φ n), fun n ↦ hf₀_cont (φ n), fun n ↦ hf₀_supp (φ n), hφ⟩

/-- For an `SFinite` regular Haar measure `μ` on a locally compact abelian group `G`,
`fourierConv μ f g` agrees almost everywhere with the pointwise convolution integral
`fun x ↦ ∫ u, f u * g (x - u) ∂μ`, without requiring second countability of `G`. -/
theorem fourierConv_ae_eq (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] [SFinite μ]
    (f g : Lp ℂ 1 μ) :
    fourierConv μ f g =ᵐ[μ] fun x ↦ ∫ u, f u * g (x - u) ∂μ := by
  classical
  have : SigmaCompactSpace G := sigmaCompactSpace_of_sfinite_addHaar μ
  have : SigmaFinite μ := inferInstance
  obtain ⟨fn, hfn_cont, _, hfn_ae⟩ :=
    exists_seq_continuous_hasCompactSupport_tendsto_ae μ f
  obtain ⟨gn, hgn_cont, _, hgn_ae⟩ :=
    exists_seq_continuous_hasCompactSupport_tendsto_ae μ g
  let fLim : G → ℂ := fun x ↦
    if hx : ∃ l : ℂ, Tendsto (fun n ↦ fn n x) atTop (𝓝 l) then hx.choose else 0
  let gLim : G → ℂ := fun x ↦
    if hx : ∃ l : ℂ, Tendsto (fun n ↦ gn n x) atTop (𝓝 l) then hx.choose else 0
  have hf_ae : fLim =ᵐ[μ] f := by
    filter_upwards [hfn_ae] with x hx
    have hex : ∃ l : ℂ, Tendsto (fun n ↦ fn n x) atTop (𝓝 l) := ⟨f x, hx⟩
    simp only [fLim, hex, ↓reduceDIte]
    exact tendsto_nhds_unique hex.choose_spec hx
  have hg_ae : gLim =ᵐ[μ] g := by
    filter_upwards [hgn_ae] with x hx
    have hex : ∃ l : ℂ, Tendsto (fun n ↦ gn n x) atTop (𝓝 l) := ⟨g x, hx⟩
    simp only [gLim, hex, ↓reduceDIte]
    exact tendsto_nhds_unique hex.choose_spec hx
  have hfLim_meas : Measurable fLim :=
    measurable_pointwiseLimit fn (fun n ↦ (hfn_cont n).measurable) fLim
      (fun x hx ↦ by simp only [fLim, hx, ↓reduceDIte]; exact hx.choose_spec)
      (fun x hx ↦ by simp [fLim, hx])
  have hgSub_meas : Measurable (fun p : G × G ↦ gLim (p.1 - p.2)) :=
    measurable_pointwiseLimit (fun n (p : G × G) ↦ gn n (p.1 - p.2))
      (fun n ↦ measurable_prod_of_sigmaCompact_r1 ((hgn_cont n).comp continuous_sub))
      (fun p ↦ gLim (p.1 - p.2))
      (fun p hp ↦ by simp only [gLim, hp, ↓reduceDIte]; exact hp.choose_spec)
      (fun p hp ↦ by simp [gLim, hp])
  let F : G × G → ℂ := fun p ↦ fLim p.2 * gLim (p.1 - p.2)
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) :=
    ((hfLim_meas.comp measurable_snd).mul hgSub_meas).aestronglyMeasurable
  have hgLim_int : Integrable gLim μ := (L1.integrable_coeFn g).congr hg_ae.symm
  have hfLim_int : Integrable fLim μ := (L1.integrable_coeFn f).congr hf_ae.symm
  have hF_int : Integrable F (μ.prod μ) := by
    refine (integrable_prod_iff' hF_meas).2 ⟨.of_forall fun u ↦ ?_, ?_⟩
    · exact (hgLim_int.comp_sub_right u).const_mul (fLim u)
    · have hnorm_eq : (fun u ↦ ∫ x, ‖F (x, u)‖ ∂μ) =
          fun u ↦ ‖fLim u‖ * ∫ x, ‖gLim x‖ ∂μ := by
        ext u
        simp_rw [F, norm_mul, integral_const_mul, integral_sub_right_eq_self (fun y ↦ ‖gLim y‖) u]
      rw [hnorm_eq]
      exact hfLim_int.norm.mul_const _
  have hpointwise (x : G) :
      ∫ u, fLim u * gLim (x - u) ∂μ = ∫ u, f u * g (x - u) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hf_ae, (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving.ae hg_ae]
      with u hu₁ hu₂
    rw [hu₁, hu₂]
  have hae_lim : fourierConv μ f g =ᵐ[μ] fun x ↦ ∫ u, fLim u * gLim (x - u) ∂μ := by
    refine (L1.integrable_coeFn (fourierConv μ f g)).ae_eq_of_forall_setIntegral_eq
      (fourierConv μ f g : G → ℂ) (fun x ↦ ∫ u, fLim u * gLim (x - u) ∂μ)
      hF_int.integral_prod_left fun s hs _ ↦ ?_
    let T := setIntegralFunctional μ s
    have hT (h : Lp ℂ 1 μ) : T h = ∫ x in s, h x ∂μ := rfl
    have hshift (u : G) : ∫ x in s, lcaShift μ u g x ∂μ = ∫ x in s, gLim (x - u) ∂μ := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [coeFn_lcaShift μ u g,
        (measurePreserving_sub_right μ u).quasiMeasurePreserving.ae hg_ae] with x hx₁ hx₂
      exact hx₁.trans hx₂.symm
    have hLHS : ∫ x in s, fourierConv μ f g x ∂μ =
        ∫ u, fLim u * ∫ x in s, gLim (x - u) ∂μ ∂μ := by
      rw [← hT, fourierConv_eq_integral_lcaShift,
        ← T.integral_comp_comm (integrable_smul_lcaShift μ (L1.integrable_coeFn f) g)]
      refine integral_congr_ae ?_
      filter_upwards [hf_ae] with u hu
      rw [map_smul, hT, hshift, smul_eq_mul, hu]
    have hF_res : Integrable F ((μ.restrict s).prod μ) :=
      hF_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    rw [hLHS]
    calc ∫ u, fLim u * ∫ x in s, gLim (x - u) ∂μ ∂μ
        = ∫ u, ∫ x in s, F (x, u) ∂μ ∂μ := by
          refine integral_congr_ae (.of_forall fun u ↦ ?_)
          simp only [F, integral_const_mul]
      _ = ∫ x in s, ∫ u, F (x, u) ∂μ ∂μ := (integral_integral_swap hF_res).symm
  filter_upwards [hae_lim] with x hx
  exact hx.trans (hpointwise x)

end Convolution

section FourierTransform

section Eval

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- Pointwise evaluation of the $L^1$ Fourier transform of `f : Lp ℂ 1 μ` at a Pontryagin
character `χ : PontryaginDual (Multiplicative G)`:
$$\mathcal{F}(f)(\chi) = \int_G f(x)\,\overline{\chi(x)}\,d\mu(x).$$ -/
def lcaFourierEval (μ : Measure G) (f : Lp ℂ 1 μ)
    (χ : PontryaginDual (Multiplicative G)) : ℂ :=
  ∫ x, f x * star (χ (Multiplicative.ofAdd x) : ℂ) ∂μ

/-- Definitional unfolding of `lcaFourierEval`. -/
theorem lcaFourierEval_def (μ : Measure G) (f : Lp ℂ 1 μ)
    (χ : PontryaginDual (Multiplicative G)) :
    lcaFourierEval μ f χ = ∫ x, f x * star (χ (Multiplicative.ofAdd x) : ℂ) ∂μ :=
  rfl

/-- Evaluation formula for `lcaFourierEval`. -/
@[simp, grind =]
theorem lcaFourierEval_apply (μ : Measure G) (f : Lp ℂ 1 μ)
    (χ : PontryaginDual (Multiplicative G)) :
    lcaFourierEval μ f χ = ∫ x, f x * star (χ (Multiplicative.ofAdd x) : ℂ) ∂μ :=
  rfl

private theorem integrable_mul_star_char [OpensMeasurableSpace G] (μ : Measure G) (f : Lp ℂ 1 μ)
    (χ : PontryaginDual (Multiplicative G)) :
    Integrable (fun x ↦ f x * star (χ (Multiplicative.ofAdd x) : ℂ)) μ := by
  have hcont : Continuous (fun x : G ↦ star (χ (Multiplicative.ofAdd x) : ℂ)) :=
    continuous_star.comp (continuous_subtype_val.comp ((map_continuous χ).comp continuous_ofAdd))
  refine (L1.integrable_coeFn f).norm.mono'
    ((Lp.aestronglyMeasurable f).mul hcont.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
  rw [norm_mul, norm_star, Circle.norm_coe, mul_one]

/-- The $L^1$ norm bound for the Fourier transform: `‖lcaFourierEval μ f χ‖ ≤ ‖f‖`. -/
theorem norm_lcaFourierEval_le (μ : Measure G) (f : Lp ℂ 1 μ)
    (χ : PontryaginDual (Multiplicative G)) :
    ‖lcaFourierEval μ f χ‖ ≤ ‖f‖ := by
  rw [L1.norm_eq_integral_norm]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, norm_star, Circle.norm_coe, mul_one]

/-- Additivity of `lcaFourierEval` in the $L^1$ argument. -/
theorem lcaFourierEval_add [OpensMeasurableSpace G] (μ : Measure G) (f g : Lp ℂ 1 μ)
    (χ : PontryaginDual (Multiplicative G)) :
    lcaFourierEval μ (f + g) χ = lcaFourierEval μ f χ + lcaFourierEval μ g χ := by
  rw [lcaFourierEval_def, lcaFourierEval_def, lcaFourierEval_def,
    ← integral_add (integrable_mul_star_char μ f χ) (integrable_mul_star_char μ g χ)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with x hx
  rw [hx, Pi.add_apply, add_mul]

/-- Complex scalar homogeneity of `lcaFourierEval` in the $L^1$ argument. -/
theorem lcaFourierEval_smul (μ : Measure G) (c : ℂ) (f : Lp ℂ 1 μ)
    (χ : PontryaginDual (Multiplicative G)) :
    lcaFourierEval μ (c • f) χ = c * lcaFourierEval μ f χ := by
  rw [lcaFourierEval_def, lcaFourierEval_def, ← smul_eq_mul, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Shift modulation identity:
`lcaFourierEval μ (lcaShift μ z f) χ = star (χ z) * lcaFourierEval μ f χ`. -/
theorem lcaFourierEval_lcaShift [MeasurableAdd G] (μ : Measure G) [μ.IsAddRightInvariant]
    (f : Lp ℂ 1 μ) (z : G) (χ : PontryaginDual (Multiplicative G)) :
    lcaFourierEval μ (lcaShift μ z f) χ =
      star (χ (Multiplicative.ofAdd z) : ℂ) * lcaFourierEval μ f χ := by
  rw [lcaFourierEval_def, lcaFourierEval_def, ← integral_const_mul]
  have hcoe : (fun x ↦ lcaShift μ z f x * star (χ (Multiplicative.ofAdd x) : ℂ)) =ᵐ[μ]
      fun x ↦ f (x - z) * star (χ (Multiplicative.ofAdd x) : ℂ) := by
    filter_upwards [coeFn_lcaShift μ z f] with x hx
    rw [hx]
  rw [integral_congr_ae hcoe,
    ← integral_add_right_eq_self (fun u ↦ f (u - z) * star (χ (Multiplicative.ofAdd u) : ℂ)) z]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right]
  have hchar : star (χ (Multiplicative.ofAdd (u + z)) : ℂ) =
      star (χ (Multiplicative.ofAdd z) : ℂ) * star (χ (Multiplicative.ofAdd u) : ℂ) := by
    rw [ofAdd_add, map_mul, Circle.coe_mul, star_mul', mul_comm]
  rw [hchar]
  ring

/-- Extension of `lcaFourierEval μ f` to `WithZero (PontryaginDual (Multiplicative G))`
representing $\widehat{G} \cup \{0\}$, sending `0 ↦ 0` and
`(χ : WithZero _) ↦ lcaFourierEval μ f χ`. -/
def lcaFourierEvalWithZero (μ : Measure G) (f : Lp ℂ 1 μ) :
    WithZero (PontryaginDual (Multiplicative G)) → ℂ :=
  WithZero.recZeroCoe 0 (lcaFourierEval μ f)

/-- Definitional unfolding of `lcaFourierEvalWithZero`. -/
theorem lcaFourierEvalWithZero_def (μ : Measure G) (f : Lp ℂ 1 μ) :
    lcaFourierEvalWithZero μ f = WithZero.recZeroCoe 0 (lcaFourierEval μ f) :=
  rfl

/-- `lcaFourierEvalWithZero` vanishes at `0`. -/
@[simp, grind =]
theorem lcaFourierEvalWithZero_zero (μ : Measure G) (f : Lp ℂ 1 μ) :
    lcaFourierEvalWithZero μ f 0 = 0 :=
  rfl

/-- `lcaFourierEvalWithZero` agrees with `lcaFourierEval` on elements of `PontryaginDual`. -/
@[simp, grind =]
theorem lcaFourierEvalWithZero_coe (μ : Measure G) (f : Lp ℂ 1 μ)
    (χ : PontryaginDual (Multiplicative G)) :
    lcaFourierEvalWithZero μ f (χ : WithZero (PontryaginDual (Multiplicative G))) =
      lcaFourierEval μ f χ :=
  rfl

end Eval

section ContinuityAndCocompact

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [MeasurableSpace G] [BorelSpace G]

private theorem exists_isCompact_isClosed_setIntegral_norm_compl_lt (μ : Measure G)
    [μ.InnerRegularCompactLTTop] {f : G → ℂ} (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set G, IsCompact K ∧ IsClosed K ∧ ∫ x in Kᶜ, ‖f x‖ ∂μ < ε := by
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  obtain ⟨s, hs_meas, hs_fin, hs_tail⟩ := exists_setLIntegral_compl_lt hf.2.ne hε2
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_setLIntegral_lt_of_measure_lt hf.2.ne hε2
  obtain ⟨K, _, hK_comp, hK_cl, hdiff_lt⟩ :=
    hs_meas.exists_isCompact_isClosed_sdiff_lt hs_fin.ne hδ_pos.ne'
  have hcompl_sub : Kᶜ ⊆ sᶜ ∪ (s \ K) := fun x hx ↦
    (em (x ∈ s)).elim (fun hxs ↦ Or.inr ⟨hxs, hx⟩) Or.inl
  have hlint_lt : ∫⁻ x in Kᶜ, ‖f x‖ₑ ∂μ < ENNReal.ofReal ε := by
    calc ∫⁻ x in Kᶜ, ‖f x‖ₑ ∂μ
        ≤ ∫⁻ x in sᶜ ∪ (s \ K), ‖f x‖ₑ ∂μ := lintegral_mono_set hcompl_sub
      _ ≤ (∫⁻ x in sᶜ, ‖f x‖ₑ ∂μ) + ∫⁻ x in s \ K, ‖f x‖ₑ ∂μ := lintegral_union_le _ _ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add hs_tail (hδ (s \ K) hdiff_lt)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
  refine ⟨K, hK_comp, hK_cl, ?_⟩
  rw [integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable.restrict]
  have hfin : ∫⁻ x in Kᶜ, ‖f x‖ₑ ∂μ ≠ ⊤ := (hlint_lt.trans_le le_top).ne
  simpa [ENNReal.toReal_ofReal hε.le] using
    (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr hlint_lt

/-- Continuity of `lcaFourierEval μ f` with respect to the compact-open topology on
`PontryaginDual (Multiplicative G)` for any regular measure `μ` (without requiring `T2Space G` or
`SecondCountableTopology G`). -/
theorem continuous_lcaFourierEval (μ : Measure G) [μ.InnerRegularCompactLTTop] (f : Lp ℂ 1 μ) :
    Continuous (lcaFourierEval μ f) := by
  rw [continuous_iff_continuousAt]
  intro γ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, hK_cl, htail⟩ := exists_isCompact_isClosed_setIntegral_norm_compl_lt μ
    (L1.integrable_coeFn f) (show 0 < ε / 4 by positivity)
  have hK_meas : MeasurableSet K := hK_cl.measurableSet
  let M : ℝ := (∫ x, ‖f x‖ ∂μ) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
  let δ : ℝ := ε / (4 * M)
  have hδ : 0 < δ := by positivity
  have hK' : IsCompact (Multiplicative.ofAdd '' K) := hK.image continuous_ofAdd
  have hnhds : PontryaginDual.compactBall γ₀ (Multiplicative.ofAdd '' K) δ ∈ 𝓝 γ₀ :=
    (PontryaginDual.isOpen_compactBall γ₀ hK' δ).mem_nhds
      (PontryaginDual.self_mem_compactBall γ₀ _ hδ)
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨PontryaginDual.compactBall γ₀ (Multiplicative.ofAdd '' K) δ, hnhds, fun γ hγ ↦ ?_⟩
  rw [dist_eq_norm]
  have hdiff_int : Integrable (fun x ↦ f x *
      (star (γ (Multiplicative.ofAdd x) : ℂ) - star (γ₀ (Multiplicative.ofAdd x) : ℂ))) μ :=
    ((integrable_mul_star_char μ f γ).sub (integrable_mul_star_char μ f γ₀)).congr
      (.of_forall fun x ↦ by
        change f x * star (γ (Multiplicative.ofAdd x) : ℂ) -
            f x * star (γ₀ (Multiplicative.ofAdd x) : ℂ) = _
        ring)
  have hdiff : lcaFourierEval μ f γ - lcaFourierEval μ f γ₀ =
      ∫ x, f x * (star (γ (Multiplicative.ofAdd x) : ℂ) -
        star (γ₀ (Multiplicative.ofAdd x) : ℂ)) ∂μ := by
    rw [lcaFourierEval_def, lcaFourierEval_def,
      ← integral_sub (integrable_mul_star_char μ f γ) (integrable_mul_star_char μ f γ₀)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    ring
  rw [hdiff, ← integral_add_compl hK_meas hdiff_int]
  have hK_part : ‖∫ x in K, f x * (star (γ (Multiplicative.ofAdd x) : ℂ) -
      star (γ₀ (Multiplicative.ofAdd x) : ℂ)) ∂μ‖ ≤ ε / 4 := by
    have hpt : ∀ x ∈ K, ‖f x * (star (γ (Multiplicative.ofAdd x) : ℂ) -
        star (γ₀ (Multiplicative.ofAdd x) : ℂ))‖ ≤ δ * ‖f x‖ := by
      intro x hx
      rw [norm_mul, ← star_sub, norm_star, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hγ (Multiplicative.ofAdd x) (Set.mem_image_of_mem _ hx)).le (norm_nonneg _)
    calc ‖∫ x in K, f x * (star (γ (Multiplicative.ofAdd x) : ℂ) -
            star (γ₀ (Multiplicative.ofAdd x) : ℂ)) ∂μ‖
        ≤ ∫ x in K, ‖f x * (star (γ (Multiplicative.ofAdd x) : ℂ) -
            star (γ₀ (Multiplicative.ofAdd x) : ℂ))‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in K, δ * ‖f x‖ ∂μ :=
          setIntegral_mono_on hdiff_int.norm.integrableOn
            ((L1.integrable_coeFn f).norm.const_mul δ).integrableOn hK_meas hpt
      _ ≤ ∫ x, δ * ‖f x‖ ∂μ :=
          setIntegral_le_integral ((L1.integrable_coeFn f).norm.const_mul δ)
            (.of_forall fun _ ↦ by positivity)
      _ = δ * ∫ x, ‖f x‖ ∂μ := integral_const_mul δ _
      _ ≤ δ * M := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε / 4 := by
          dsimp [δ]
          field_simp [hM.ne']
  have hKc_part : ‖∫ x in Kᶜ, f x * (star (γ (Multiplicative.ofAdd x) : ℂ) -
      star (γ₀ (Multiplicative.ofAdd x) : ℂ)) ∂μ‖ ≤ ε / 2 := by
    have hpt : ∀ x ∈ Kᶜ, ‖f x * (star (γ (Multiplicative.ofAdd x) : ℂ) -
        star (γ₀ (Multiplicative.ofAdd x) : ℂ))‖ ≤ 2 * ‖f x‖ := by
      intro x _
      rw [norm_mul, mul_comm]
      have h2 : ‖star (γ (Multiplicative.ofAdd x) : ℂ) -
          star (γ₀ (Multiplicative.ofAdd x) : ℂ)‖ ≤ 2 := by
        have htri := norm_sub_le (star (γ (Multiplicative.ofAdd x) : ℂ))
          (star (γ₀ (Multiplicative.ofAdd x) : ℂ))
        rw [norm_star, norm_star, Circle.norm_coe, Circle.norm_coe] at htri
        linarith
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    calc ‖∫ x in Kᶜ, f x * (star (γ (Multiplicative.ofAdd x) : ℂ) -
            star (γ₀ (Multiplicative.ofAdd x) : ℂ)) ∂μ‖
        ≤ ∫ x in Kᶜ, ‖f x * (star (γ (Multiplicative.ofAdd x) : ℂ) -
            star (γ₀ (Multiplicative.ofAdd x) : ℂ))‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Kᶜ, 2 * ‖f x‖ ∂μ :=
          setIntegral_mono_on hdiff_int.norm.integrableOn
            ((L1.integrable_coeFn f).norm.const_mul 2).integrableOn hK_meas.compl hpt
      _ = 2 * ∫ x in Kᶜ, ‖f x‖ ∂μ := integral_const_mul 2 _
      _ ≤ 2 * (ε / 4) := by linarith
      _ = ε / 2 := by ring
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem isCompact_pontryaginDual_mapsTo {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {K : Set H} (_hK : IsCompact K)
    (hK_nhds : K ∈ 𝓝 (1 : H)) :
    IsCompact {χ : PontryaginDual H | Set.MapsTo χ K {w : Circle | ‖(w : ℂ) - 1‖ ≤ 1 / 2}} := by
  let W₀ : Set Circle := {w : Circle | ‖(w : ℂ) - 1‖ ≤ 1 / 2}
  let Vn : ℕ → Set Circle := fun n ↦ Circle.centeredArc (π / 2 ^ (n + 1))
  have hVn : ∀ n x, x ∈ Vn n ↔ |Complex.arg x| < π / 2 ^ (n + 1) := fun n x ↦
    Circle.mem_centeredArc (z := x) (div_le_self Real.pi_pos.le (one_le_pow₀ one_le_two))
  have hW₀_sub : W₀ ⊆ Vn 0 := by
    intro w hw
    rw [hVn 0 w, pow_one]
    have hre_le : 1 - (w : ℂ).re ≤ 1 / 2 := by
      have hre : ((1 : ℂ) - (w : ℂ)).re ≤ ‖(1 : ℂ) - (w : ℂ)‖ := Complex.re_le_norm _
      rw [norm_sub_rev] at hre
      simpa [W₀] using hre.trans hw
    have hre_pos : 0 < (w : ℂ).re := by linarith
    exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre_pos)
  have hV : ∀ {n x}, x ∈ Vn n → x * x ∈ Vn n → x ∈ Vn (n + 1) := by
    intro n x h1 h2
    rw [hVn] at h1 h2 ⊢
    rwa [Circle.coe_mul, Complex.arg_mul x.coe_ne_zero x.coe_ne_zero,
      ← two_mul, abs_mul, abs_two, ← lt_div_iff₀' two_pos, div_div, ← pow_succ] at h2
    apply Set.Ioo_subset_Ioc_self
    rw [← two_mul, Set.mem_Ioo, ← abs_lt, abs_mul, abs_two, ← lt_div_iff₀' two_pos]
    refine h1.trans_le ?_
    gcongr
    exact le_self_pow₀ one_le_two n.succ_ne_zero
  have hVo : Filter.HasBasis (nhds (1 : Circle)) (fun _ ↦ True) Vn := by
    simpa [Vn] using Circle.hasBasis_centeredArc_div_two_pow
  let U_aux : ℕ → {S : Set H | S ∈ nhds (1 : H)} :=
    Nat.rec ⟨K, hK_nhds⟩ fun _ S ↦
      let h := exists_closed_nhds_one_inv_eq_mul_subset S.2
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let U : ℕ → Set H := fun n ↦ (U_aux n).1
  have hU1 : ∀ n, U n ∈ nhds (1 : H) := fun n ↦ (U_aux n).2
  have hU2 : ∀ n, U (n + 1) * U (n + 1) ⊆ U n :=
    fun n ↦ (Classical.choose_spec (exists_closed_nhds_one_inv_eq_mul_subset (U_aux n).2)).2.2.2
  have hU3 : ∀ n, U (n + 1) ⊆ U n :=
    fun n x hx ↦ hU2 n (mul_one x ▸ Set.mul_mem_mul hx (mem_of_mem_nhds (hU1 (n + 1))))
  have hU4 : ∀ f : H →* Circle, Set.MapsTo f K W₀ → ∀ n, Set.MapsTo f (U n) (Vn n) := by
    intro f hf n
    induction n with
    | zero => exact hf.mono_right hW₀_sub
    | succ n ih =>
      exact fun x hx ↦ hV (ih (hU3 n hx)) (map_mul f x x ▸ ih (hU2 n (Set.mul_mem_mul hx hx)))
  let S₁ : Set (H →* Circle) := {f | Set.MapsTo f K W₀}
  let S₂ : Set (PontryaginDual H) := {f | Set.MapsTo f K W₀}
  let S₃ : Set C(H, Circle) := ContinuousMonoidHom.toContinuousMap '' S₂
  let S₄ : Set (H → Circle) := (↑) '' S₃
  have hEqAt : EquicontinuousAt (fun f : S₁ ↦ (f : H → Circle)) 1 := by
    rw [hVo.uniformity_of_nhds_one.equicontinuousAt_iff_right]
    refine fun n _ ↦ Filter.eventually_iff_exists_mem.mpr ⟨U n, hU1 n, fun x hx ⟨f, hf⟩ ↦ ?_⟩
    rw [Set.mem_ofPred_eq, map_one, div_one]
    exact hU4 f hf n hx
  have hEq1 : Equicontinuous ((↑) : S₁ → H → Circle) :=
    equicontinuous_of_equicontinuousAt_one _ hEqAt
  have hS4 : S₄ = ((↑) : (H →* Circle) → (H → Circle)) '' S₁ := by
    ext f
    constructor
    · rintro ⟨-, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hEq1.continuous ⟨g, hg⟩⟩, ⟨⟨g, hEq1.continuous ⟨g, hg⟩⟩, hg, rfl⟩, rfl⟩
  have hEq3 : Equicontinuous ((↑) : S₃ → H → Circle) := by
    rw [equicontinuous_iff_range, ← Set.image_eq_range] at hEq1 ⊢
    rwa [← hS4] at hEq1
  have hS4' : S₄ = Set.pi K (fun _ ↦ W₀) ∩ Set.range ((↑) : (H →* Circle) → (H → Circle)) := by
    simp_rw [hS4, Set.ext_iff, Set.mem_image, S₁, Set.mem_ofPred_eq]
    exact fun f ↦ ⟨fun ⟨g, hg, hf⟩ ↦ hf ▸ ⟨hg, g, rfl⟩, fun ⟨hg, g, hf⟩ ↦ ⟨g, hf ▸ hg, hf⟩⟩
  have hW₀_closed : IsClosed W₀ :=
    isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const
  have hS4_closed : IsClosed S₄ :=
    hS4'.symm ▸
      (isClosed_set_pi (fun _ _ ↦ hW₀_closed)).inter (MonoidHom.isClosed_range_coe H Circle)
  exact (ContinuousMonoidHom.isInducing_toContinuousMap H Circle).isCompact_iff.mpr
    (ArzelaAscoli.isCompact_of_equicontinuous S₃ hS4_closed.isCompact hEq3)

variable [LocallyCompactSpace G]

/-- Riemann–Lebesgue lemma on locally compact abelian groups: `lcaFourierEval μ f` vanishes at
infinity (along `cocompact`) on `PontryaginDual (Multiplicative G)`. -/
theorem tendsto_cocompact_lcaFourierEval (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (f : Lp ℂ 1 μ) :
    Tendsto (lcaFourierEval μ f) (cocompact (PontryaginDual (Multiplicative G))) (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  have hnhds : {z : G | ‖lcaShift μ z f - f‖ < ε / 2} ∈ 𝓝 (0 : G) :=
    ((continuous_lcaShift μ f).sub continuous_const).norm.continuousAt.eventually
      (isOpen_Iio.mem_nhds (by simpa using half_pos hε))
  obtain ⟨K, hK_nhds, hK_sub, hK⟩ := local_compact_nhds hnhds
  let K' : Set (Multiplicative G) := Multiplicative.ofAdd '' K
  have hK' : IsCompact K' := hK.image continuous_ofAdd
  have hK'_nhds : K' ∈ 𝓝 (1 : Multiplicative G) := by
    have hpre : K' = Multiplicative.toAdd ⁻¹' K := by
      ext x
      simp [K']
    rw [hpre]
    exact continuous_toAdd.continuousAt.preimage_mem_nhds hK_nhds
  let C : Set (PontryaginDual (Multiplicative G)) :=
    {χ | Set.MapsTo χ K' {w : Circle | ‖(w : ℂ) - 1‖ ≤ 1 / 2}}
  have hC : IsCompact C := isCompact_pontryaginDual_mapsTo hK' hK'_nhds
  refine Filter.eventually_iff.2 (Filter.mem_cocompact.2 ⟨C, hC, fun χ hχ ↦ ?_⟩)
  change ‖lcaFourierEval μ f χ‖ < ε
  by_contra! hle
  apply hχ
  rintro y ⟨z, hz, rfl⟩
  have hdiff : lcaFourierEval μ f χ - lcaFourierEval μ (lcaShift μ z f) χ =
      (1 - star (χ (Multiplicative.ofAdd z) : ℂ)) * lcaFourierEval μ f χ := by
    rw [lcaFourierEval_lcaShift, sub_mul, one_mul]
  have hsub : lcaFourierEval μ f χ - lcaFourierEval μ (lcaShift μ z f) χ =
      lcaFourierEval μ (f - lcaShift μ z f) χ := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ (lcaShift μ z f), lcaFourierEval_add,
      lcaFourierEval_smul, neg_one_mul]
  have hmul_lt : ‖1 - star (χ (Multiplicative.ofAdd z) : ℂ)‖ * ε < ε / 2 := by
    calc ‖1 - star (χ (Multiplicative.ofAdd z) : ℂ)‖ * ε
        ≤ ‖1 - star (χ (Multiplicative.ofAdd z) : ℂ)‖ * ‖lcaFourierEval μ f χ‖ :=
          mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ = ‖lcaFourierEval μ (f - lcaShift μ z f) χ‖ := by rw [← norm_mul, ← hdiff, hsub]
      _ ≤ ‖f - lcaShift μ z f‖ := norm_lcaFourierEval_le μ _ χ
      _ = ‖lcaShift μ z f - f‖ := norm_sub_rev _ _
      _ < ε / 2 := hK_sub hz
  have hlt_half : ‖(χ (Multiplicative.ofAdd z) : ℂ) - 1‖ < 1 / 2 := by
    have hnorm : ‖(χ (Multiplicative.ofAdd z) : ℂ) - 1‖ =
        ‖1 - star (χ (Multiplicative.ofAdd z) : ℂ)‖ := by
      rw [← norm_star, star_sub, star_one, norm_sub_rev]
    rw [hnorm]
    have hdiv : ε / 2 = (1 / 2) * ε := by ring
    rw [hdiv] at hmul_lt
    exact lt_of_mul_lt_mul_right hmul_lt hε.le
  exact hlt_half.le

end ContinuityAndCocompact

section BundledTransforms

section LpTop

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
  [OpensMeasurableSpace G]

/-- The $L^1$ Fourier transform bundled as a continuous $\mathbb{C}$-linear contraction into the
Banach algebra of bounded functions `lp (fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) ∞`. -/
def lcaFourierTransformLpTop (μ : Measure G) :
    Lp ℂ 1 μ →L[ℂ] lp (fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        (⟨lcaFourierEval μ f,
          memℓp_infty ⟨‖f‖, by rintro _ ⟨χ, rfl⟩; exact norm_lcaFourierEval_le μ f χ⟩⟩ :
          lp (fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) ∞)
      map_add' := fun f g ↦ lp.ext <| funext fun χ ↦ lcaFourierEval_add μ f g χ
      map_smul' := fun c f ↦ lp.ext <| funext fun χ ↦ lcaFourierEval_smul μ c f χ }
    1 fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg f) fun χ ↦ norm_lcaFourierEval_le μ f χ

/-- Definitional unfolding of `lcaFourierTransformLpTop`. -/
theorem lcaFourierTransformLpTop_def (μ : Measure G) :
    lcaFourierTransformLpTop μ =
      LinearMap.mkContinuous
        { toFun := fun f ↦
            (⟨lcaFourierEval μ f,
              memℓp_infty ⟨‖f‖, by rintro _ ⟨χ, rfl⟩; exact norm_lcaFourierEval_le μ f χ⟩⟩ :
              lp (fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) ∞)
          map_add' := fun f g ↦ lp.ext <| funext fun χ ↦ lcaFourierEval_add μ f g χ
          map_smul' := fun c f ↦ lp.ext <| funext fun χ ↦ lcaFourierEval_smul μ c f χ }
        1 (fun f ↦ by
          rw [one_mul]
          exact lp.norm_le_of_forall_le (norm_nonneg f) fun χ ↦ norm_lcaFourierEval_le μ f χ) :=
  rfl

/-- Evaluation formula for `lcaFourierTransformLpTop`. -/
@[simp, grind =]
theorem lcaFourierTransformLpTop_apply (μ : Measure G) (f : Lp ℂ 1 μ)
    (χ : PontryaginDual (Multiplicative G)) :
    lcaFourierTransformLpTop μ f χ = lcaFourierEval μ f χ :=
  rfl

/-- Norm bound for `lcaFourierTransformLpTop`: `‖lcaFourierTransformLpTop μ f‖ ≤ ‖f‖`. -/
theorem norm_lcaFourierTransformLpTop_apply_le (μ : Measure G) (f : Lp ℂ 1 μ) :
    ‖lcaFourierTransformLpTop μ f‖ ≤ ‖f‖ :=
  lp.norm_le_of_forall_le (norm_nonneg f) fun χ ↦ norm_lcaFourierEval_le μ f χ

end LpTop

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The $L^1$ **Fourier transform** $\mathcal{F} : L^1(G) \to C_0(\widehat{G})$ bundled as a
continuous $\mathbb{C}$-linear contraction. -/
def lcaFourierTransform (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] :
    Lp ℂ 1 μ →L[ℂ] C₀(PontryaginDual (Multiplicative G), ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := lcaFourierEval μ f
          continuous_toFun := continuous_lcaFourierEval μ f
          zero_at_infty' := tendsto_cocompact_lcaFourierEval μ f }
      map_add' := fun f g ↦ ZeroAtInftyContinuousMap.ext fun χ ↦ lcaFourierEval_add μ f g χ
      map_smul' := fun c f ↦ ZeroAtInftyContinuousMap.ext fun χ ↦ lcaFourierEval_smul μ c f χ }
    1 fun f ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro χ
      exact norm_lcaFourierEval_le μ f χ

/-- Definitional unfolding of `lcaFourierTransform`. -/
theorem lcaFourierTransform_def (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular] :
    lcaFourierTransform μ =
      LinearMap.mkContinuous
        { toFun := fun f ↦
            { toFun := lcaFourierEval μ f
              continuous_toFun := continuous_lcaFourierEval μ f
              zero_at_infty' := tendsto_cocompact_lcaFourierEval μ f }
          map_add' := fun f g ↦ ZeroAtInftyContinuousMap.ext fun χ ↦ lcaFourierEval_add μ f g χ
          map_smul' := fun c f ↦
            ZeroAtInftyContinuousMap.ext fun χ ↦ lcaFourierEval_smul μ c f χ }
        1 (fun f ↦ by
          rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
            BoundedContinuousFunction.norm_le (norm_nonneg f)]
          intro χ
          exact norm_lcaFourierEval_le μ f χ) :=
  rfl

/-- Evaluation formula for `lcaFourierTransform`. -/
@[simp, grind =]
theorem lcaFourierTransform_apply (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (f : Lp ℂ 1 μ) (χ : PontryaginDual (Multiplicative G)) :
    lcaFourierTransform μ f χ = lcaFourierEval μ f χ :=
  rfl

/-- Norm bound for `lcaFourierTransform`: `‖lcaFourierTransform μ f‖ ≤ ‖f‖`. -/
theorem norm_lcaFourierTransform_apply_le (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (f : Lp ℂ 1 μ) :
    ‖lcaFourierTransform μ f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro χ
  exact norm_lcaFourierEval_le μ f χ

/-- Pointwise Fourier convolution property:
`lcaFourierEval μ (fourierConv μ f g) χ = lcaFourierEval μ f χ * lcaFourierEval μ g χ`. -/
theorem lcaFourierEval_fourierConv (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (f g : Lp ℂ 1 μ) (χ : PontryaginDual (Multiplicative G)) :
    lcaFourierEval μ (fourierConv μ f g) χ =
      lcaFourierEval μ f χ * lcaFourierEval μ g χ := by
  let Λ : Lp ℂ 1 μ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ lcaFourierEval μ h χ
        map_add' := fun h₁ h₂ ↦ lcaFourierEval_add μ h₁ h₂ χ
        map_smul' := fun c h ↦ lcaFourierEval_smul μ c h χ }
      1 fun h ↦ by simpa using norm_lcaFourierEval_le μ h χ
  have hΛ (h : Lp ℂ 1 μ) : Λ h = lcaFourierEval μ h χ := rfl
  rw [← hΛ, fourierConv_eq_integral_lcaShift,
    ← Λ.integral_comp_comm (integrable_smul_lcaShift μ (L1.integrable_coeFn f) g)]
  simp_rw [map_smul, hΛ, lcaFourierEval_lcaShift, smul_eq_mul, ← mul_assoc]
  rw [integral_mul_const]
  rfl

/-- Fourier convolution property in $C_0(\widehat{G})$:
`lcaFourierTransform μ (fourierConv μ f g) = lcaFourierTransform μ f * lcaFourierTransform μ g`. -/
theorem lcaFourierTransform_fourierConv (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (f g : Lp ℂ 1 μ) :
    lcaFourierTransform μ (fourierConv μ f g) =
      lcaFourierTransform μ f * lcaFourierTransform μ g :=
  ZeroAtInftyContinuousMap.ext fun χ ↦ lcaFourierEval_fourierConv μ f g χ

/-- Fourier convolution property in $\ell^\infty(\widehat{G})$:
`lcaFourierTransformLpTop μ (fourierConv μ f g) =`
`lcaFourierTransformLpTop μ f * lcaFourierTransformLpTop μ g`. -/
theorem lcaFourierTransformLpTop_fourierConv (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (f g : Lp ℂ 1 μ) :
    lcaFourierTransformLpTop μ (fourierConv μ f g) =
      lcaFourierTransformLpTop μ f * lcaFourierTransformLpTop μ g :=
  lp.ext <| funext fun χ ↦ lcaFourierEval_fourierConv μ f g χ

end BundledTransforms

end FourierTransform

section ShiftLemma

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Shift-convolution identity on $L^1(G, \mu; \mathbb{C})$: for any $g \in L^1(G)$ and
$x, y \in G$,
$$L_x g \star_{\mathcal{F}} L_y g = g \star_{\mathcal{F}} L_{x + y} g.$$ -/
theorem fourierConv_lcaShift (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (g : Lp ℂ 1 μ) (x y : G) :
    fourierConv μ (lcaShift μ x g) (lcaShift μ y g) =
      fourierConv μ g (lcaShift μ (x + y) g) := by
  rw [fourierConv_eq_integral_lcaShift, fourierConv_eq_integral_lcaShift]
  have h1 : (∫ u, (lcaShift μ x g) u • lcaShift μ u (lcaShift μ y g) ∂μ) =
      ∫ u, g (u - x) • lcaShift μ (u + y) g ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lcaShift μ x g] with u hu
    rw [hu, lcaShift_add]
  rw [h1, ← integral_add_right_eq_self (fun u ↦ g (u - x) • lcaShift μ (u + y) g) x]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right, add_assoc, lcaShift_add]

end ShiftLemma

section Characterization

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Every nonzero continuous $\mathbb{C}$-linear functional $\Lambda : L^1(G) \to \mathbb{C}$
satisfying $\Lambda(f \star_{\mathcal{F}} g) = \Lambda(f) \Lambda(g)$ is given by Fourier
evaluation at a continuous character $\chi \in \widehat{G}$. -/
theorem exists_char_of_fourierConv_hom (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (Λ : Lp ℂ 1 μ →L[ℂ] ℂ) (hΛ_ne : Λ ≠ 0)
    (hΛ_mul : ∀ f g : Lp ℂ 1 μ, Λ (fourierConv μ f g) = Λ f * Λ g) :
    ∃ χ : PontryaginDual (Multiplicative G), ∀ f : Lp ℂ 1 μ, Λ f = lcaFourierEval μ f χ := by
  obtain ⟨f₀, hf₀⟩ := ContinuousLinearMap.exists_ne_zero hΛ_ne
  let gStar : Lp ℂ 1 μ := (Λ f₀)⁻¹ • f₀
  have hgStar : Λ gStar = 1 := by
    simp [gStar, map_smul, smul_eq_mul, inv_mul_cancel₀ hf₀]
  let χFun : G → ℂ := fun x ↦ star (Λ (lcaShift μ x gStar))
  have hzero : χFun 0 = 1 := by
    simp [χFun, lcaShift_zero, hgStar]
  have hadd : ∀ x y : G, χFun (x + y) = χFun x * χFun y := by
    intro x y
    have hmul : Λ (lcaShift μ x gStar) * Λ (lcaShift μ y gStar) =
        Λ (lcaShift μ (x + y) gStar) := by
      calc Λ (lcaShift μ x gStar) * Λ (lcaShift μ y gStar)
          = Λ (fourierConv μ (lcaShift μ x gStar) (lcaShift μ y gStar)) :=
            (hΛ_mul _ _).symm
        _ = Λ (fourierConv μ gStar (lcaShift μ (x + y) gStar)) := by
            rw [fourierConv_lcaShift]
        _ = Λ gStar * Λ (lcaShift μ (x + y) gStar) := hΛ_mul _ _
        _ = Λ (lcaShift μ (x + y) gStar) := by rw [hgStar, one_mul]
    simpa [χFun, star_mul'] using congrArg star hmul.symm
  have hcont : Continuous χFun :=
    continuous_star.comp (Λ.continuous.comp (continuous_lcaShift μ gStar))
  have hbdd : ∀ x : G, ‖χFun x‖ ≤ ‖Λ‖ * ‖gStar‖ := fun x ↦ by
    calc ‖χFun x‖ = ‖Λ (lcaShift μ x gStar)‖ := norm_star _
      _ ≤ ‖Λ‖ * ‖lcaShift μ x gStar‖ := Λ.le_opNorm _
      _ = ‖Λ‖ * ‖gStar‖ := by rw [norm_lcaShift]
  have hnsmul (z : G) (n : ℕ) : χFun (n • z) = χFun z ^ n := by
    induction n with
    | zero => simp [hzero]
    | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]
  have hnot_gt : ∀ z : G, ¬ (1 < ‖χFun z‖) := by
    intro z hlt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((Filter.tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hlt)) (‖Λ‖ * ‖gStar‖ + 1))
    have h1 : ‖Λ‖ * ‖gStar‖ + 1 ≤ ‖χFun (N • z)‖ := by
      simpa [hnsmul, norm_pow] using hN N le_rfl
    linarith [hbdd (N • z)]
  have hnorm : ∀ x : G, ‖χFun x‖ = 1 := by
    intro x
    have hmul_one : ‖χFun x‖ * ‖χFun (-x)‖ = 1 := by
      calc ‖χFun x‖ * ‖χFun (-x)‖ = ‖χFun x * χFun (-x)‖ := (norm_mul _ _).symm
        _ = ‖χFun (x + -x)‖ := by rw [← hadd]
        _ = ‖χFun 0‖ := by rw [add_neg_cancel]
        _ = 1 := by rw [hzero, norm_one]
    have hle1 : ‖χFun x‖ ≤ 1 := not_lt.1 (hnot_gt x)
    have hle2 : ‖χFun (-x)‖ ≤ 1 := not_lt.1 (hnot_gt (-x))
    nlinarith [norm_nonneg (χFun x), norm_nonneg (χFun (-x))]
  let χ : PontryaginDual (Multiplicative G) :=
    { toFun := fun x ↦ ⟨χFun x.toAdd, mem_sphere_zero_iff_norm.mpr (hnorm x.toAdd)⟩
      map_one' := Subtype.ext hzero
      map_mul' := fun x y ↦ Subtype.ext (hadd x.toAdd y.toAdd)
      continuous_toFun := (hcont.comp continuous_toAdd).subtype_mk _ }
  refine ⟨χ, fun f ↦ ?_⟩
  have hconj (x : G) : star (χ (Multiplicative.ofAdd x) : ℂ) = Λ (lcaShift μ x gStar) := by
    change star (χFun x) = Λ (lcaShift μ x gStar)
    simp [χFun]
  have hint : lcaFourierEval μ f χ = Λ (fourierConv μ f gStar) := by
    rw [lcaFourierEval_def, fourierConv_eq_integral_lcaShift,
      ← Λ.integral_comp_comm (integrable_smul_lcaShift μ (L1.integrable_coeFn f) gStar)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [map_smul, smul_eq_mul, hconj]
  calc Λ f = Λ f * Λ gStar := by rw [hgStar, mul_one]
    _ = Λ (fourierConv μ f gStar) := (hΛ_mul f gStar).symm
    _ = lcaFourierEval μ f χ := hint.symm

/-- Uniqueness refinement of `exists_char_of_fourierConv_hom`: the representing character
`χ : PontryaginDual (Multiplicative G)` is unique. -/
theorem existsUnique_char_of_fourierConv_hom (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (Λ : Lp ℂ 1 μ →L[ℂ] ℂ) (hΛ_ne : Λ ≠ 0)
    (hΛ_mul : ∀ f g : Lp ℂ 1 μ, Λ (fourierConv μ f g) = Λ f * Λ g) :
    ∃! χ : PontryaginDual (Multiplicative G), ∀ f : Lp ℂ 1 μ, Λ f = lcaFourierEval μ f χ := by
  obtain ⟨χ, hχ⟩ := exists_char_of_fourierConv_hom μ Λ hΛ_ne hΛ_mul
  refine ⟨χ, hχ, fun ψ hψ ↦ ?_⟩
  obtain ⟨f₀, hf₀⟩ := ContinuousLinearMap.exists_ne_zero hΛ_ne
  refine PontryaginDual.ext fun a ↦ Circle.ext ?_
  have hstar : star (ψ a : ℂ) * Λ f₀ = star (χ a : ℂ) * Λ f₀ := by
    have ha : Multiplicative.ofAdd a.toAdd = a := rfl
    calc star (ψ a : ℂ) * Λ f₀
        = star (ψ (Multiplicative.ofAdd a.toAdd) : ℂ) * lcaFourierEval μ f₀ ψ := by
          rw [ha, hψ f₀]
      _ = lcaFourierEval μ (lcaShift μ a.toAdd f₀) ψ :=
          (lcaFourierEval_lcaShift μ f₀ a.toAdd ψ).symm
      _ = Λ (lcaShift μ a.toAdd f₀) := (hψ _).symm
      _ = lcaFourierEval μ (lcaShift μ a.toAdd f₀) χ := hχ _
      _ = star (χ (Multiplicative.ofAdd a.toAdd) : ℂ) * lcaFourierEval μ f₀ χ :=
          lcaFourierEval_lcaShift μ f₀ a.toAdd χ
      _ = star (χ a : ℂ) * Λ f₀ := by rw [ha, hχ f₀]
  exact star_inj.1 (mul_right_cancel₀ hf₀ hstar)

/-- **Characterization of the Fourier transform via convolution**: any bounded $\mathbb{C}$-linear
operator $T : L^1(G) \to \ell^\infty(\widehat{G})$ satisfying the Fourier convolution property
$T(f \star_{\mathcal{F}} g) = T(f) T(g)$ factors as $T(f) = \mathcal{F}(f) \circ \theta$ for a
map $\theta : \widehat{G} \to \widehat{G} \cup \{0\}$ such that $\theta(\phi) = 0$ if and only if
$T(f)(\phi) = 0$ for every $f \in L^1(G)$. -/
theorem characterization_of_fourierTransform (μ : Measure G) [μ.IsAddHaarMeasure] [μ.Regular]
    (T : Lp ℂ 1 μ →L[ℂ] lp (fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) ∞)
    (hconv : ∀ f g : Lp ℂ 1 μ, T (fourierConv μ f g) = T f * T g) :
    ∃ θ : PontryaginDual (Multiplicative G) → WithZero (PontryaginDual (Multiplicative G)),
      (∀ f : Lp ℂ 1 μ, ⇑(T f) = lcaFourierEvalWithZero μ f ∘ θ) ∧
      (∀ φ : PontryaginDual (Multiplicative G), θ φ = 0 ↔ ∀ f : Lp ℂ 1 μ, T f φ = 0) := by
  classical
  let Tφ (φ : PontryaginDual (Multiplicative G)) : Lp ℂ 1 μ →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : PontryaginDual (Multiplicative G) ↦ ℂ) ∞ φ).comp T
  have hTφ (φ : PontryaginDual (Multiplicative G)) (f : Lp ℂ 1 μ) : Tφ φ f = T f φ := rfl
  have hTφ_mul (φ : PontryaginDual (Multiplicative G)) (f g : Lp ℂ 1 μ) :
      Tφ φ (fourierConv μ f g) = Tφ φ f * Tφ φ g := by
    simp only [hTφ, hconv, lp.infty_coeFn_mul, Pi.mul_apply]
  have hex : ∀ φ : PontryaginDual (Multiplicative G), (¬ ∀ f : Lp ℂ 1 μ, T f φ = 0) →
      ∃ χ : PontryaginDual (Multiplicative G), ∀ f : Lp ℂ 1 μ, T f φ = lcaFourierEval μ f χ := by
    intro φ hφ
    have hne : Tφ φ ≠ 0 := by
      intro hz
      apply hφ
      intro f
      simpa [hTφ] using congrArg (fun L : Lp ℂ 1 μ →L[ℂ] ℂ ↦ L f) hz
    exact exists_char_of_fourierConv_hom μ (Tφ φ) hne (hTφ_mul φ)
  choose χ hχ using hex
  let θ : PontryaginDual (Multiplicative G) → WithZero (PontryaginDual (Multiplicative G)) :=
    fun φ ↦ if h : ∀ f : Lp ℂ 1 μ, T f φ = 0 then 0 else (χ φ h : WithZero _)
  refine ⟨θ, fun f ↦ funext fun φ ↦ ?_, fun φ ↦ ?_⟩
  · dsimp only [Function.comp_apply, θ]
    by_cases hφ : ∀ g : Lp ℂ 1 μ, T g φ = 0
    · rw [dite_eq_left hφ, hφ f, lcaFourierEvalWithZero_zero]
    · rw [dite_eq_right hφ, lcaFourierEvalWithZero_coe, hχ φ hφ f]
  · dsimp only [θ]
    by_cases hφ : ∀ f : Lp ℂ 1 μ, T f φ = 0
    · rw [dite_eq_left hφ]
      exact ⟨fun _ ↦ hφ, fun _ ↦ rfl⟩
    · rw [dite_eq_right hφ]
      exact ⟨fun h0 ↦ absurd h0 WithZero.coe_ne_zero, fun h ↦ absurd h hφ⟩

end Characterization

section Witnesses

/-- Concrete non-vanishing evaluation of `lcaFourierTransformLpTop` on `ℝ` with Lebesgue measure,
tested against the indicator class of `(0, 1)` at the trivial character `1`. -/
theorem real_lcaFourierTransformLpTop_indicator_Ioo_apply_one :
    (lcaFourierTransformLpTop (volume : Measure ℝ))
        (indicatorConstLp (μ := (volume : Measure ℝ)) (1 : ℝ≥0∞)
          (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) (by simp) (1 : ℂ))
        (1 : PontryaginDual (Multiplicative ℝ)) = 1 := by
  rw [lcaFourierTransformLpTop_apply, lcaFourierEval_def]
  have h1 : (fun x : ℝ ↦
      indicatorConstLp (μ := (volume : Measure ℝ)) (1 : ℝ≥0∞)
        (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) (by simp) (1 : ℂ) x *
        star ((1 : PontryaginDual (Multiplicative ℝ)) (Multiplicative.ofAdd x) : ℂ)) =ᵐ[volume]
      (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := (volume : Measure ℝ))
      (hs := (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)))
      (hμs := by simp) (c := (1 : ℂ))] with x hx
    simp [hx]
  rw [integral_congr_ae h1, integral_indicator_const (1 : ℂ) measurableSet_Ioo]
  simp [Measure.real]

/-- Concrete intended-domain non-vacuity witness for `characterization_of_fourierTransform`:
on `ℝ` with Lebesgue measure and `T = lcaFourierTransformLpTop volume`, all theorem hypotheses
hold, `T f ≠ 0` for the indicator of `(0, 1)`, and the resulting map `θ` satisfies `θ 1 = 1`. -/
theorem exists_theta_real_lcaFourierTransformLpTop :
    ∃ (θ : PontryaginDual (Multiplicative ℝ) → WithZero (PontryaginDual (Multiplicative ℝ)))
      (f : Lp ℂ 1 (volume : Measure ℝ)),
      (lcaFourierTransformLpTop (volume : Measure ℝ)) f ≠ 0 ∧
      θ (1 : PontryaginDual (Multiplicative ℝ)) =
        ((1 : PontryaginDual (Multiplicative ℝ)) :
          WithZero (PontryaginDual (Multiplicative ℝ))) ∧
      (∀ g : Lp ℂ 1 (volume : Measure ℝ),
        ⇑((lcaFourierTransformLpTop (volume : Measure ℝ)) g) =
          lcaFourierEvalWithZero (volume : Measure ℝ) g ∘ θ) ∧
      (∀ φ : PontryaginDual (Multiplicative ℝ),
        θ φ = 0 ↔ ∀ g : Lp ℂ 1 (volume : Measure ℝ),
          (lcaFourierTransformLpTop (volume : Measure ℝ)) g φ = 0) := by
  let T := lcaFourierTransformLpTop (volume : Measure ℝ)
  let f : Lp ℂ 1 (volume : Measure ℝ) :=
    indicatorConstLp (μ := (volume : Measure ℝ)) (1 : ℝ≥0∞)
      (measurableSet_Ioo : MeasurableSet (Set.Ioo (0 : ℝ) 1)) (by simp) (1 : ℂ)
  obtain ⟨θ, hfac, hzero⟩ := characterization_of_fourierTransform (volume : Measure ℝ) T
    (lcaFourierTransformLpTop_fourierConv (volume : Measure ℝ))
  have h1 : T f 1 = 1 := real_lcaFourierTransformLpTop_indicator_Ioo_apply_one
  have hf_ne : T f ≠ 0 := by
    intro hTf
    have hev : T f (1 : PontryaginDual (Multiplicative ℝ)) = 0 := by simp [hTf]
    rw [h1] at hev
    exact one_ne_zero hev
  have hθ1_ne : θ 1 ≠ 0 := by
    intro h0
    have hev := (hzero 1).1 h0 f
    rw [h1] at hev
    exact one_ne_zero hev
  obtain ⟨χ₁, hχ₁⟩ := WithZero.ne_zero_iff_exists.1 hθ1_ne
  have huniq := existsUnique_char_of_fourierConv_hom (volume : Measure ℝ)
    ((lp.evalCLM ℂ (fun _ : PontryaginDual (Multiplicative ℝ) ↦ ℂ) ∞ 1).comp T)
    (fun h0 ↦ by
      have hev : T f 1 = 0 := congrArg (fun L ↦ L f) h0
      rw [h1] at hev
      exact one_ne_zero hev)
    (fun g₁ g₂ ↦ by
      change T (fourierConv volume g₁ g₂) 1 = T g₁ 1 * T g₂ 1
      rw [lcaFourierTransformLpTop_fourierConv]
      rfl)
  have hχ₁_eq : χ₁ = 1 := by
    refine huniq.unique (fun g ↦ ?_) (fun g ↦ rfl)
    have hfg := congrFun (hfac g) 1
    change T g 1 = lcaFourierEvalWithZero volume g (θ 1) at hfg
    rw [← hχ₁, lcaFourierEvalWithZero_coe] at hfg
    exact hfg
  refine ⟨θ, f, hf_ne, ?_, hfac, hzero⟩
  rw [← hχ₁, hχ₁_eq]

end Witnesses

end Papers.arxiv_2208_09654
