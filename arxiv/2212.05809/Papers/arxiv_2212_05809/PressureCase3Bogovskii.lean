/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05809.Bogovskii
public import Papers.arxiv_2212_05809.Cylindrical
public import Papers.arxiv_2212_05809.CylindricalBoxIntegrals
public import Papers.arxiv_2212_05809.CutoffEnergyBasic
public import Papers.arxiv_2212_05809.Poincare
public import Papers.arxiv_2212_05809.PoincareCase3

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# 3D Cylindrical-Box Bogovskii Potential and Box Integration Helpers for Case (iii)

Provides the 3D Bogovskii solution operator on the cylindrical coordinate box
`(R - 1, R) × (0, 2π) × (0, 1)` with `H¹₀` derivative `L²` bounds and integration-by-parts
identities (`exists_bogovskii_box3D_ibp`), together with global `C¹` radial reciprocal
regularization (`invReg1`), smoothness lemmas for cylindrical components and partial derivatives,
and box Cauchy--Schwarz bounds used in the Case (iii) pressure flux estimate of `arXiv:2212.05809`.

## Main declarations

* `Papers.arxiv_2212_05809.IsBoxSobolevField`, `Papers.arxiv_2212_05809.HasBoxIBP`,
  `Papers.arxiv_2212_05809.exists_bogovskii_box3D_ibp`:
  3D Bogovskii vector potential and weak cylindrical partial derivatives on
  `(R - 1, R) × (0, 2π) × (0, 1)` with `L²` energy bounds and integration-by-parts identities.
* `Papers.arxiv_2212_05809.boxIntP3`, `Papers.arxiv_2212_05809.boxDomP3`,
  `Papers.arxiv_2212_05809.abs_boxIntP3_mul_le_of_linear_R_invR`:
  3D coordinate-box integration and Cauchy--Schwarz bounds for `R` and `R⁻¹` weighted terms.

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3.3:
* 3D Bogovskii representation `\eqref{eq: divV=rur_case3}`--`\eqref{eq: I3_case3}`:
  `IsBoxSobolevField`, `HasBoxIBP`, `exists_bogovskii_box3D_ibp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

section SmoothAndRegHelpers

private abbrev e3P (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i (1 : ℝ)
/-- Three-dimensional Euclidean ambient space `ℝ³`. -/
abbrev Euclid3P := EuclideanSpace ℝ (Fin 3)
/-- Restricted Lebesgue measure on the open 3D parameter box `unitBox3DOpen`. -/
abbrev μBoxP : Measure Euclid3P := volume.restrict (unitBox3DOpen : Set Euclid3P)
/-- Hilbert Sobolev space `H¹((0, 1) × (0, 2π) × (0, 1))` on the open 3D unit box. -/
abbrev W1pBoxP := TauCeti.W1p volume unitBox3DOpen 2

/-- Closed 3D cylindrical coordinate box `[R - 1, R] × [0, 2π] × [0, 1]` in `((r, θ), z)`. -/
abbrev boxDomP3 (R : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  (Icc (R - 1) R ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) 1

/-- Iterated integral over `(r, θ, z) ∈ (R - 1, R) × (0, 2π) × (0, 1)`. -/
abbrev boxIntP3 (R : ℝ) (g : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, g r θ z

/-- Definitional expansion of `boxIntP3`. -/
lemma boxIntP3_def (R : ℝ) (g : ℝ → ℝ → ℝ → ℝ) :
    boxIntP3 R g =
      ∫ r in (R - 1)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, g r θ z := rfl

/-- First cylindrical coordinate projection `((r, θ), z) ↦ r`. -/
abbrev fst1P : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.1

/-- Second cylindrical coordinate projection `((r, θ), z) ↦ θ`. -/
abbrev snd1P : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.2

/-- Third cylindrical coordinate projection `((r, θ), z) ↦ z`. -/
abbrev snd2P : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.2

/-- Smoothness of `fst1P`. -/
lemma contDiff_fst1P : ContDiff ℝ ∞ fst1P := contDiff_fst.comp contDiff_fst

/-- Smoothness of `snd1P`. -/
lemma contDiff_snd1P : ContDiff ℝ ∞ snd1P := contDiff_snd.comp contDiff_fst

/-- Smoothness of `snd2P`. -/
lemma contDiff_snd2P : ContDiff ℝ ∞ snd2P := contDiff_snd

/-- Continuity of `fst1P`. -/
lemma continuous_fst1P : Continuous fst1P := contDiff_fst1P.continuous

/-- Global `C¹` radial reciprocal extension equal to `r⁻¹` for `r ≥ 1` and `2 - r` for `r ≤ 1`. -/
def invReg1 (r : ℝ) : ℝ := if 1 ≤ r then r⁻¹ else 2 - r

/-- `invReg1 r` equals `r⁻¹` whenever `1 ≤ r`. -/
lemma invReg1_eq_inv {r : ℝ} (hr : 1 ≤ r) : invReg1 r = r⁻¹ := by
  simp only [invReg1, hr, ↓reduceIte]

private lemma hasDerivAt_invReg1 (r : ℝ) :
    HasDerivAt invReg1 (if 1 ≤ r then -r⁻¹ ^ 2 else -1) r := by
  by_cases hgt : 1 < r
  · simp only [hgt.le, ↓reduceIte]
    have hcongr : invReg1 =ᶠ[nhds r] fun x : ℝ ↦ x⁻¹ :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun x hx ↦ by
        simp only [invReg1, le_of_lt hx, ↓reduceIte]
    simpa [inv_pow] using (hasDerivAt_inv (by linarith : r ≠ 0)).congr_of_eventuallyEq hcongr
  · by_cases hlt : r < 1
    · simp only [not_le.mpr hlt, ↓reduceIte]
      have hd : HasDerivAt (fun x : ℝ ↦ 2 - x) (-1) r := by
        convert (hasDerivAt_const r (2 : ℝ)).sub (hasDerivAt_id r) using 1
        · ext x; simp
        · norm_num
      have hcongr : invReg1 =ᶠ[nhds r] fun x : ℝ ↦ 2 - x :=
        Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦ by
          simp only [invReg1, not_le.mpr hx, ↓reduceIte]
      exact hd.congr_of_eventuallyEq hcongr
    · have hr1 : r = 1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst hr1; simp only [le_refl, ↓reduceIte, inv_one, one_pow]
      rw [hasDerivAt_iff_tendsto_slope]
      have hcongr : (fun t : ℝ ↦ if 1 ≤ t then -t⁻¹ else -1) =ᶠ[nhdsWithin 1 ({1}ᶜ)]
          slope invReg1 (1 : ℝ) := by
        refine Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ ?_
        have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr ht
        rw [slope_def_field]
        by_cases hle : 1 ≤ t
        · have hne0 : t ≠ 0 := by linarith
          simp only [invReg1, hle, le_refl, ↓reduceIte, inv_one]; field_simp [hne0, hsub]; ring
        · simp only [invReg1, hle, le_refl, ↓reduceIte, inv_one]; field_simp [hsub]; ring
      have hcont_g : Continuous (fun t : ℝ ↦ if 1 ≤ t then -t⁻¹ else -1) :=
        continuous_if_le (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
          (continuous_id : Continuous fun x : ℝ ↦ x)
          (((continuousOn_id : ContinuousOn (fun x : ℝ ↦ x) _).inv₀
            fun x (hx : 1 ≤ x) ↦ by dsimp only [id]; linarith).neg)
          continuous_const.continuousOn fun x hx ↦ by rw [← hx]; norm_num
      have hlim := (hcont_g.tendsto 1).mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℝ)))
      simp only [le_refl, ↓reduceIte, inv_one] at hlim; exact hlim.congr' hcongr

/-- `C¹` regularity of `invReg1` on `ℝ`. -/
lemma contDiff_invReg1 : ContDiff ℝ 1 invReg1 := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_invReg1 r).differentiableAt, ?_⟩
  rw [show deriv invReg1 = fun r : ℝ ↦ if 1 ≤ r then -r⁻¹ ^ 2 else -1 from
    funext fun r ↦ (hasDerivAt_invReg1 r).deriv]
  exact continuous_if_le (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
    (continuous_id : Continuous fun x : ℝ ↦ x)
    ((((continuousOn_id : ContinuousOn (fun x : ℝ ↦ x) _).inv₀
      fun x (hx : 1 ≤ x) ↦ by dsimp only [id]; linarith).pow 2).neg)
    continuous_const.continuousOn fun x hx ↦ by rw [← hx]; norm_num

/-- Smoothness of `p ↦ cylPoint (r p) (θ p) (z p)` for smooth coordinate functions `r, θ, z`. -/
lemma contDiff_cylPointP3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r θ z : E → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ) (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (fun p ↦ cylPoint (r p) (θ p) (z p)) := by
  have heq : (fun p ↦ cylPoint (r p) (θ p) (z p)) = fun p ↦
      (r p * Real.cos (θ p)) • e3P 0 + (r p * Real.sin (θ p)) • e3P 1 + (z p) • e3P 2 := by
    funext p; ext i; fin_cases i <;> simp [cylPoint_def, vec3_apply, e3P, EuclideanSpace.single]
  rw [heq]
  exact (((hr.mul (Real.contDiff_cos.comp hθ)).smul contDiff_const).add
    ((hr.mul (Real.contDiff_sin.comp hθ)).smul contDiff_const)).add (hz.smul contDiff_const)

/-- Continuity of the cylindrical parametrization `((r, θ), z) ↦ cylPoint r θ z`. -/
lemma continuous_cylPoint3P3 :
    Continuous (fun p : (ℝ × ℝ) × ℝ ↦ cylPoint p.1.1 p.1.2 p.2) :=
  (contDiff_cylPointP3 contDiff_fst1P contDiff_snd1P contDiff_snd2P).continuous

/-- Smoothness of the cylindrical components `(u^r, u^θ, u^z)` in `(r, θ, z)` for smooth `u`. -/
lemma contDiff_cylCompP
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylRadialComp u q.1.1 q.1.2 q.2) ∧
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylSwirlComp u q.1.1 q.1.2 q.2) ∧
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ cylAxialComp u q.1.1 q.1.2 q.2) := by
  have hpt := contDiff_cylPointP3 contDiff_fst1P contDiff_snd1P contDiff_snd2P
  have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp (hu.comp hpt)
  have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp (hu.comp hpt)
  have hc2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (hu.comp hpt)
  exact ⟨(hc0.mul (Real.contDiff_cos.comp contDiff_snd1P)).add
      (hc1.mul (Real.contDiff_sin.comp contDiff_snd1P)),
    (hc0.neg.mul (Real.contDiff_sin.comp contDiff_snd1P)).add
      (hc1.mul (Real.contDiff_cos.comp contDiff_snd1P)), hc2⟩

/-- Continuity of the squared Frobenius norm `gradNormSq3 u` for smooth `u`. -/
lemma continuous_gradNormSq3P3
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiff ℝ ∞ u) : Continuous (gradNormSq3 u) := by
  have hsq : ∀ i j : Fin 3, Continuous (fun x ↦ (vecPartialDeriv i u x).ofLp j ^ 2) := fun i j ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp
      ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)).pow 2
  convert (((hsq 0 0).add (hsq 0 1)).add (hsq 0 2)).add
    ((((hsq 1 0).add (hsq 1 1)).add (hsq 1 2)).add
      (((hsq 2 0).add (hsq 2 1)).add (hsq 2 2))) using 1
  funext x; simp only [gradNormSq3_def, Fin.sum_univ_three, Pi.add_apply]; ring

end SmoothAndRegHelpers

section BogovskiiBox3DIBP

/-- Measurability, square-integrability, and `L²` bound `∫ w² ≤ B2` on `boxDomP3 R`. -/
def IsBoxSobolevField (R : ℝ) (w : ℝ → ℝ → ℝ → ℝ) (B2 : ℝ) : Prop :=
  Measurable (fun q : (ℝ × ℝ) × ℝ ↦ w q.1.1 q.1.2 q.2) ∧
  IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ w q.1.1 q.1.2 q.2 ^ 2) (boxDomP3 R) volume ∧
  boxIntP3 R (fun r θ z ↦ w r θ z ^ 2) ≤ B2

/-- Zero-trace integration-by-parts property on `boxDomP3 R` against `C¹` test functions `G`. -/
def HasBoxIBP (R : ℝ) (w dr_w dθ_w dz_w : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ {G : ℝ → ℝ → ℝ → ℝ}, ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) →
    boxIntP3 R (fun r θ z ↦ cylPartialR G r θ z * w r θ z) =
      -boxIntP3 R (fun r θ z ↦ G r θ z * dr_w r θ z) ∧
    boxIntP3 R (fun r θ z ↦ cylPartialTheta G r θ z * w r θ z) =
      -boxIntP3 R (fun r θ z ↦ G r θ z * dθ_w r θ z) ∧
    boxIntP3 R (fun r θ z ↦ cylPartialZ G r θ z * w r θ z) =
      -boxIntP3 R (fun r θ z ↦ G r θ z * dz_w r θ z)

/-- Bounded linear Bogovskii right-inverse on the 3D unit parameter box `unitBox3DOpen`. -/
def bogovskiiOpBoxP : Lp ℝ 2 μBoxP →L[ℝ] TauCeti.PDE.SobolevH10Vec unitBox3DOpen :=
  Classical.choose exists_bogovskii_unitBox3D

private lemma bogovskiiOpBoxP_div (g : Lp ℝ 2 μBoxP)
    (hmean : ∫ x in (unitBox3DOpen : Set Euclid3P), (g : Euclid3P → ℝ) x = 0) :
    TauCeti.PDE.sobolevDivH10L (bogovskiiOpBoxP g) = g :=
  Classical.choose_spec exists_bogovskii_unitBox3D g hmean

/-- Positive squared-norm constant `‖bogovskiiOpBoxP‖² + 1` for the 3D unit-box Bogovskii
operator. -/
def bogovskiiBox3DConstP : ℝ := ‖bogovskiiOpBoxP‖ ^ 2 + 1

/-- Positivity of `bogovskiiBox3DConstP`. -/
lemma bogovskiiBox3DConstP_pos : 0 < bogovskiiBox3DConstP := by
  dsimp only [bogovskiiBox3DConstP]; positivity

private def evalBox3DP (R : ℝ) (u : Lp ℝ 2 μBoxP) (r θ z : ℝ) : ℝ :=
  (u : Euclid3P → ℝ) (WithLp.toLp 2 ![r - (R - 1), θ, z])

private def toEuclid3P (p : (ℝ × ℝ) × ℝ) : Euclid3P := WithLp.toLp 2 ![p.1.1, p.1.2, p.2]

private def equivEuclid3P : (ℝ × ℝ) × ℝ ≃ᵐ (Fin 3 → ℝ) :=
  (MeasurableEquiv.prodAssoc).trans
    (((MeasurableEquiv.refl ℝ).prodCongr (@MeasurableEquiv.finTwoArrow ℝ _).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm)

private lemma measurableEmbedding_toEuclid3P : MeasurableEmbedding toEuclid3P := by
  have heq : toEuclid3P = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ∘ equivEuclid3P := by
    funext p; ext i; fin_cases i <;> rfl
  rw [heq]; exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding.comp
    equivEuclid3P.measurableEmbedding

private lemma measurePreserving_toEuclid3P : MeasurePreserving toEuclid3P volume volume := by
  have heq : toEuclid3P = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ∘ equivEuclid3P := by
    funext p; ext i; fin_cases i <;> rfl
  rw [heq]
  exact (PiLp.volume_preserving_toLp (ι := Fin 3)).comp
    ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.comp
      (((MeasurePreserving.id (volume : Measure ℝ)).prod
        (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm).comp
        (MeasureTheory.measurePreserving_prodAssoc
          (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ))))

private lemma preimage_unitBox3DOpenP :
    toEuclid3P ⁻¹' (unitBox3DOpen : Set Euclid3P) =
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) ×ˢ Ioo (0 : ℝ) 1 := by
  ext p; change toEuclid3P p ∈ (unitBox3DOpen : Set (EuclideanSpace ℝ (Fin 3))) ↔ _
  rw [mem_unitBox3DOpen_iff]; simp [toEuclid3P, mem_prod]; tauto

private lemma integrableOn_unitBox3DOpenP_iff {h : Euclid3P → ℝ} :
    IntegrableOn h (unitBox3DOpen : Set Euclid3P) volume ↔
      IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ h (toEuclid3P p))
        ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) 1) volume := by
  rw [← measurePreserving_toEuclid3P.integrableOn_comp_preimage measurableEmbedding_toEuclid3P,
    preimage_unitBox3DOpenP, IntegrableOn, IntegrableOn]
  have hres : (volume : Measure ((ℝ × ℝ) × ℝ)).restrict
      ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) ×ˢ Ioo (0 : ℝ) 1) =
      (volume : Measure ((ℝ × ℝ) × ℝ)).restrict
        ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) 1) := by
    conv_lhs =>
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.volume_eq_prod,
        ← Measure.prod_restrict, ← Measure.prod_restrict]
      simp only [restrict_Ioo_eq_restrict_Icc]
      rw [Measure.prod_restrict, Measure.prod_restrict,
        ← MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.volume_eq_prod]
  rw [hres]; rfl

private lemma integral_unitBox3DOpenP_eq {h : Euclid3P → ℝ}
    (hh : IntegrableOn h (unitBox3DOpen : Set Euclid3P) volume) :
    (∫ x in (unitBox3DOpen : Set Euclid3P), h x) =
      ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ∫ z in (0 : ℝ)..1, h (toEuclid3P ((s, θ), z)) := by
  have hh_ioc : IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ h (toEuclid3P p))
      ((Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi)) ×ˢ Ioc (0 : ℝ) 1) volume :=
    (integrableOn_unitBox3DOpenP_iff.mp hh).mono_set
      (Set.prod_mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        Set.Ioc_subset_Icc_self)
  have hh12 : IntegrableOn (fun p : ℝ × ℝ ↦ ∫ z in Ioc (0 : ℝ) 1, h (toEuclid3P (p, z)))
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi)) volume := by
    have h' := hh_ioc
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h'
    exact h'.integral_prod_left
  have hres : (volume : Measure ((ℝ × ℝ) × ℝ)).restrict
      ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) (2 * Real.pi)) ×ˢ Ioo (0 : ℝ) 1) =
      (volume : Measure ((ℝ × ℝ) × ℝ)).restrict
        ((Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (2 * Real.pi)) ×ˢ Ioc (0 : ℝ) 1) := by
    conv_lhs =>
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.volume_eq_prod,
        ← Measure.prod_restrict, ← Measure.prod_restrict]
      simp only [restrict_Ioo_eq_restrict_Ioc]
      rw [Measure.prod_restrict, Measure.prod_restrict,
        ← MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.volume_eq_prod]
  rw [← measurePreserving_toEuclid3P.setIntegral_preimage_emb measurableEmbedding_toEuclid3P,
    preimage_unitBox3DOpenP, hres,
    Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hh_ioc,
    Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hh12,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun (μ := volume) (E := ℝ)
    (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1)) fun s _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by positivity)]
  refine setIntegral_congr_fun (μ := volume) (E := ℝ)
    (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (2 * Real.pi))) fun θ _ ↦ ?_
  rw [← intervalIntegral.integral_of_le zero_le_one]

private lemma integral_shift_box3DP (R : ℝ) {g : ℝ → ℝ → ℝ → ℝ} :
    (∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, g (R - 1 + s) θ z) =
      boxIntP3 R g := by
  simpa [sub_add_cancel] using intervalIntegral.integral_comp_add_left
    (fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1, g r θ z) (R - 1) (a := 0) (b := 1)

private lemma integrableOn_shift_box3DP_iff (R : ℝ) {g : ℝ → ℝ → ℝ → ℝ} :
    IntegrableOn (fun p : (ℝ × ℝ) × ℝ ↦ g (R - 1 + p.1.1) p.1.2 p.2)
        ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) 1) volume ↔
      IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2) (boxDomP3 R) volume := by
  let e : (ℝ × ℝ) × ℝ ≃ᵐ (ℝ × ℝ) × ℝ :=
    ((MeasurableEquiv.addLeft (R - 1)).prodCongr (MeasurableEquiv.refl ℝ)).prodCongr
      (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e volume volume :=
    ((measurePreserving_add_left volume (R - 1)).prod (MeasurePreserving.id volume)).prod
      (MeasurePreserving.id volume)
  have he : ∀ p : (ℝ × ℝ) × ℝ, e p = ((R - 1 + p.1.1, p.1.2), p.2) := fun _ ↦ rfl
  have hpre : e ⁻¹' boxDomP3 R =
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ×ˢ Icc (0 : ℝ) 1 := by
    ext p; simp only [he, mem_preimage, mem_prod, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, ⟨h3a, h3b⟩⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨h2a, h2b⟩⟩, ⟨h3a, h3b⟩⟩
    · rintro ⟨⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, ⟨h3a, h3b⟩⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨h2a, h2b⟩⟩, ⟨h3a, h3b⟩⟩
  have h1 := hmp.integrableOn_comp_preimage e.measurableEmbedding (s := boxDomP3 R)
    (f := fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2)
  rw [hpre] at h1; exact h1

private lemma measurable_evalBox3DP (R : ℝ) (u : Lp ℝ 2 μBoxP) :
    Measurable (fun q : (ℝ × ℝ) × ℝ ↦ evalBox3DP R u q.1.1 q.1.2 q.2) :=
  (Lp.stronglyMeasurable u).measurable.comp (measurableEmbedding_toEuclid3P.measurable.comp
    ((((measurable_fst.comp measurable_fst).sub measurable_const).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd))

private lemma integrableOn_sq_evalBox3DP (R : ℝ) (u : Lp ℝ 2 μBoxP) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ evalBox3DP R u q.1.1 q.1.2 q.2 ^ 2)
      (boxDomP3 R) volume := by
  rw [← integrableOn_shift_box3DP_iff R (g := fun r θ z ↦ evalBox3DP R u r θ z ^ 2)]
  have heq : (fun p : (ℝ × ℝ) × ℝ ↦ evalBox3DP R u (R - 1 + p.1.1) p.1.2 p.2 ^ 2) =
      fun p : (ℝ × ℝ) × ℝ ↦ (u : Euclid3P → ℝ) (toEuclid3P p) ^ 2 := by
    funext p; simp [evalBox3DP, toEuclid3P]
  rw [heq, ← integrableOn_unitBox3DOpenP_iff (h := fun x : Euclid3P ↦ (u : Euclid3P → ℝ) x ^ 2)]
  exact (Lp.memLp u).integrable_sq

private lemma norm_sq_lp2P {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ x, (u : α → ℝ) x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [sq])

private lemma integral_sq_evalBox3DP (R : ℝ) (u : Lp ℝ 2 μBoxP) :
    boxIntP3 R (fun r θ z ↦ evalBox3DP R u r θ z ^ 2) = ‖u‖ ^ 2 := by
  rw [← integral_shift_box3DP R]
  have heq : ∀ s θ z, evalBox3DP R u (R - 1 + s) θ z ^ 2 =
      (u : Euclid3P → ℝ) (toEuclid3P ((s, θ), z)) ^ 2 := fun s θ z ↦ by
    simp [evalBox3DP, toEuclid3P]
  simp_rw [heq]
  rw [← integral_unitBox3DOpenP_eq (Lp.memLp u).integrable_sq, norm_sq_lp2P]

private lemma isBoxSobolevField_evalBox3DP (R : ℝ) (u : Lp ℝ 2 μBoxP) {B2 : ℝ}
    (hu_le : ‖u‖ ^ 2 ≤ B2) : IsBoxSobolevField R (evalBox3DP R u) B2 :=
  ⟨measurable_evalBox3DP R u, integrableOn_sq_evalBox3DP R u,
    (integral_sq_evalBox3DP R u).trans_le hu_le⟩

private lemma contDiff_shift3DP {k : WithTop ℕ∞} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ k (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2)) (R : ℝ) :
    ContDiff ℝ k (fun x : Euclid3P ↦ f (R - 1 + x 0) (x 1) (x 2)) :=
  hf.comp (((contDiff_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

private lemma deriv_line_eq_fderivP {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x v : E} (hg : DifferentiableAt ℝ g x) :
    deriv (fun t : ℝ ↦ g (x + t • v)) 0 = fderiv ℝ g x v := by
  have hp : HasDerivAt (fun t : ℝ ↦ x + t • v) v (0 : ℝ) := by
    simpa using (((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add x).hasDerivAt
  have hg0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by simpa using hg.hasFDerivAt
  exact (hg0.comp_hasDerivAt (0 : ℝ) hp).deriv

private lemma deriv_zero_add_constP {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c : ℝ) :
    deriv (fun t : ℝ ↦ g (c + t)) 0 = deriv g c := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c + t) 1 (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add c
  have hc := ((hg.differentiableAt (x := c + 0)).hasDerivAt.comp (0 : ℝ) h1).deriv
  simpa [Function.comp_def] using hc

private lemma fderiv_shift3DP_single {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) (R : ℝ) (x : Euclid3P)
    (i : Fin 3) :
    fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x (EuclideanSpace.single i (1 : ℝ)) =
      match i with
      | 0 => cylPartialR G (R - 1 + x 0) (x 1) (x 2)
      | 1 => cylPartialTheta G (R - 1 + x 0) (x 1) (x 2)
      | 2 => cylPartialZ G (R - 1 + x 0) (x 1) (x 2) := by
  rw [← deriv_line_eq_fderivP (((contDiff_shift3DP hG R).differentiable one_ne_zero) x)]
  fin_cases i
  · simp only [cylPartialR_def]
    have hd : Differentiable ℝ (fun ρ : ℝ ↦ G ρ (x 1) (x 2)) :=
      (hG.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).differentiable
        one_ne_zero
    have heqfn : (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (⟨0, by decide⟩ : Fin 3) (1 : ℝ)) 0)
          ((x + t • EuclideanSpace.single (⟨0, by decide⟩ : Fin 3) (1 : ℝ)) 1)
          ((x + t • EuclideanSpace.single (⟨0, by decide⟩ : Fin 3) (1 : ℝ)) 2)) =
        fun t ↦ G (R - 1 + x 0 + t) (x 1) (x 2) := by
      funext t; simp [EuclideanSpace.single, add_assoc]
    rw [heqfn, deriv_zero_add_constP hd]
  · simp only [cylPartialTheta_def]
    have hd : Differentiable ℝ (fun φ : ℝ ↦ G (R - 1 + x 0) φ (x 2)) :=
      (hG.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).differentiable
        one_ne_zero
    have heqfn : (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (⟨1, by decide⟩ : Fin 3) (1 : ℝ)) 0)
          ((x + t • EuclideanSpace.single (⟨1, by decide⟩ : Fin 3) (1 : ℝ)) 1)
          ((x + t • EuclideanSpace.single (⟨1, by decide⟩ : Fin 3) (1 : ℝ)) 2)) =
        fun t ↦ G (R - 1 + x 0) (x 1 + t) (x 2) := by funext t; simp [EuclideanSpace.single]
    rw [heqfn, deriv_zero_add_constP hd]
  · simp only [cylPartialZ_def]
    have hd : Differentiable ℝ (fun ζ : ℝ ↦ G (R - 1 + x 0) (x 1) ζ) :=
      (hG.comp ((contDiff_const.prodMk contDiff_const).prodMk contDiff_id)).differentiable
        one_ne_zero
    have heqfn : (fun t : ℝ ↦
        G (R - 1 + (x + t • EuclideanSpace.single (⟨2, by decide⟩ : Fin 3) (1 : ℝ)) 0)
          ((x + t • EuclideanSpace.single (⟨2, by decide⟩ : Fin 3) (1 : ℝ)) 1)
          ((x + t • EuclideanSpace.single (⟨2, by decide⟩ : Fin 3) (1 : ℝ)) 2)) =
        fun t ↦ G (R - 1 + x 0) (x 1) (x 2 + t) := by funext t; simp [EuclideanSpace.single]
    rw [heqfn, deriv_zero_add_constP hd]

private lemma comp_ibp_box3DP_coord (R : ℝ) (w : TauCeti.W1p0 volume unitBox3DOpen 2)
    {G dG : ℝ → ℝ → ℝ → ℝ} (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2))
    (i : Fin 3)
    (hdG : ∀ x : Euclid3P,
      fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
        (EuclideanSpace.single i (1 : ℝ)) = dG (R - 1 + x 0) (x 1) (x 2)) :
    boxIntP3 R (fun r θ z ↦ dG r θ z * evalBox3DP R (TauCeti.W1p.value (w : W1pBoxP)) r θ z) =
      -boxIntP3 R (fun r θ z ↦ G r θ z *
        evalBox3DP R (TauCeti.PDE.w1pPartialDerivL i (w : W1pBoxP)) r θ z) := by
  have hstep :
      (∫ x in (unitBox3DOpen : Set Euclid3P),
        fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
          (EuclideanSpace.single i (1 : ℝ)) * TauCeti.W1p.value (w : W1pBoxP) x) =
      -∫ x in (unitBox3DOpen : Set Euclid3P),
        G (R - 1 + x 0) (x 1) (x 2) * TauCeti.PDE.w1pPartialDerivL i (w : W1pBoxP) x := by
    linarith [integral_mul_w1pPartialDerivL_eq_neg_integral_fderiv_mul
      bornology_isBounded_unitBox3DOpen (contDiff_shift3DP hG R) i w]
  rw [← integral_shift_box3DP R, ← integral_shift_box3DP R]
  have hL : (∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      dG (R - 1 + s) θ z * evalBox3DP R (TauCeti.W1p.value (w : W1pBoxP)) (R - 1 + s) θ z) =
      ∫ x in (unitBox3DOpen : Set Euclid3P),
        fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
          (EuclideanSpace.single i (1 : ℝ)) * TauCeti.W1p.value (w : W1pBoxP) x := by
    have hint_L : IntegrableOn (fun x : Euclid3P ↦
        fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
          (EuclideanSpace.single i (1 : ℝ)) * TauCeti.W1p.value (w : W1pBoxP) x)
        (unitBox3DOpen : Set Euclid3P) volume :=
      (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitBox3DOpen
        (((contDiff_shift3DP hG R).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).integrable_mul (Lp.memLp _)
    rw [integral_unitBox3DOpenP_eq hint_L]
    refine intervalIntegral.integral_congr fun s _ ↦
      intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
    rw [hdG (toEuclid3P ((s, θ), z))]; dsimp only [toEuclid3P, evalBox3DP]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]; rfl
  have hR : (∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..1,
      G (R - 1 + s) θ z *
        evalBox3DP R (TauCeti.PDE.w1pPartialDerivL i (w : W1pBoxP)) (R - 1 + s) θ z) =
      ∫ x in (unitBox3DOpen : Set Euclid3P),
        G (R - 1 + x 0) (x 1) (x 2) * TauCeti.PDE.w1pPartialDerivL i (w : W1pBoxP) x := by
    have hint_R : IntegrableOn (fun x : Euclid3P ↦
        G (R - 1 + x 0) (x 1) (x 2) * TauCeti.PDE.w1pPartialDerivL i (w : W1pBoxP) x)
        (unitBox3DOpen : Set Euclid3P) volume :=
      (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitBox3DOpen
        (contDiff_shift3DP hG R).continuous).integrable_mul (Lp.memLp _)
    rw [integral_unitBox3DOpenP_eq hint_R]
    refine intervalIntegral.integral_congr fun s _ ↦
      intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
    dsimp only [evalBox3DP, toEuclid3P]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]; rfl
  rw [hL, hR, hstep]

private lemma comp_ibp_box3DP (R : ℝ) (w : TauCeti.W1p0 volume unitBox3DOpen 2) :
    HasBoxIBP R
      (evalBox3DP R (TauCeti.W1p.value (w : W1pBoxP)))
      (evalBox3DP R (TauCeti.PDE.w1pPartialDerivL 0 (w : W1pBoxP)))
      (evalBox3DP R (TauCeti.PDE.w1pPartialDerivL 1 (w : W1pBoxP)))
      (evalBox3DP R (TauCeti.PDE.w1pPartialDerivL 2 (w : W1pBoxP))) := fun hG ↦
  ⟨comp_ibp_box3DP_coord R w hG 0 fun x ↦ fderiv_shift3DP_single hG R x 0,
   comp_ibp_box3DP_coord R w hG 1 fun x ↦ fderiv_shift3DP_single hG R x 1,
   comp_ibp_box3DP_coord R w hG 2 fun x ↦ fderiv_shift3DP_single hG R x 2⟩

private lemma norm_w1p_value_sq_le (V : TauCeti.PDE.SobolevH10Vec unitBox3DOpen) {B2 : ℝ}
    (hV : ‖V‖ ^ 2 ≤ B2) (i : Fin 3) : ‖TauCeti.W1p.value (V i : W1pBoxP)‖ ^ 2 ≤ B2 := by
  have hH1 : ‖TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL V)‖ ^ 2 +
      ‖TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL V)‖ ^ 2 = ‖V‖ ^ 2 := by
    rw [← TauCeti.PDE.norm_sobolevH1Vec_sq_eq, TauCeti.PDE.norm_sobolevH10VecInclL]
  have hsum : ‖TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL V)‖ ^ 2 =
      ∑ k : Fin 3, ‖TauCeti.W1p.value (V k : W1pBoxP)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.PDE.sobolevH1VecValueL_apply, TauCeti.PDE.sobolevH10VecInclL_apply]
  have h1 := Finset.single_le_sum (f := fun k : Fin 3 ↦ ‖TauCeti.W1p.value (V k : W1pBoxP)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  linarith [sq_nonneg ‖TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL V)‖]

private lemma norm_w1pPartialDerivL_sq_le (V : TauCeti.PDE.SobolevH10Vec unitBox3DOpen) {B2 : ℝ}
    (hV : ‖V‖ ^ 2 ≤ B2) (i j : Fin 3) :
    ‖TauCeti.PDE.w1pPartialDerivL j (V i : W1pBoxP)‖ ^ 2 ≤ B2 := by
  have hH1 : ‖TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL V)‖ ^ 2 +
      ‖TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL V)‖ ^ 2 = ‖V‖ ^ 2 := by
    rw [← TauCeti.PDE.norm_sobolevH1Vec_sq_eq, TauCeti.PDE.norm_sobolevH10VecInclL]
  have hgrad_sum : ‖TauCeti.PDE.sobolevGradL (TauCeti.PDE.sobolevH10VecInclL V)‖ ^ 2 =
      ∑ k : Fin 3, ∑ l : Fin 3, ‖TauCeti.PDE.w1pPartialDerivL l (V k : W1pBoxP)‖ ^ 2 := by
    rw [TauCeti.PDE.norm_sobolevGradL_sq_eq]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.PDE.sum_norm_sq_w1pPartialDerivL_eq, TauCeti.PDE.sobolevH10VecInclL_apply]
  have h1 := Finset.single_le_sum
    (f := fun l : Fin 3 ↦ ‖TauCeti.PDE.w1pPartialDerivL l (V i : W1pBoxP)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum
    (f := fun k : Fin 3 ↦ ∑ l : Fin 3, ‖TauCeti.PDE.w1pPartialDerivL l (V k : W1pBoxP)‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  linarith [sq_nonneg ‖TauCeti.PDE.sobolevH1VecValueL (TauCeti.PDE.sobolevH10VecInclL V)‖]

private lemma coord_fderiv_int_eq (R : ℝ) {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2))
    (w : W1pBoxP) (i : Fin 3) {dG : ℝ → ℝ → ℝ → ℝ}
    (hdG : ∀ x : Euclid3P,
      fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
        (EuclideanSpace.single i (1 : ℝ)) = dG (R - 1 + x 0) (x 1) (x 2)) :
    (∫ x in (unitBox3DOpen : Set Euclid3P),
      fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
        (EuclideanSpace.single i (1 : ℝ)) * TauCeti.W1p.value w x) =
      boxIntP3 R (fun r θ z ↦ dG r θ z * evalBox3DP R (TauCeti.W1p.value w) r θ z) := by
  have hint : IntegrableOn (fun x : Euclid3P ↦
      fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
        (EuclideanSpace.single i (1 : ℝ)) * TauCeti.W1p.value w x)
      (unitBox3DOpen : Set Euclid3P) volume :=
    (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitBox3DOpen
      (((contDiff_shift3DP hG R).continuous_fderiv one_ne_zero).clm_apply
        continuous_const)).integrable_mul (Lp.memLp _)
  rw [integral_unitBox3DOpenP_eq hint, ← integral_shift_box3DP R]
  refine intervalIntegral.integral_congr fun s _ ↦
    intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [hdG (toEuclid3P ((s, θ), z))]
  dsimp only [evalBox3DP, toEuclid3P]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]; rfl

private lemma boxIntP3_add_open (R : ℝ) {g1 g2 : ℝ → ℝ → ℝ → ℝ}
    (h1 : IntegrableOn (fun x : Euclid3P ↦ g1 (R - 1 + x 0) (x 1) (x 2))
      (unitBox3DOpen : Set Euclid3P) volume)
    (h2 : IntegrableOn (fun x : Euclid3P ↦ g2 (R - 1 + x 0) (x 1) (x 2))
      (unitBox3DOpen : Set Euclid3P) volume) :
    boxIntP3 R g1 + boxIntP3 R g2 = boxIntP3 R (fun r θ z ↦ g1 r θ z + g2 r θ z) := by
  have heq : ∀ (g : ℝ → ℝ → ℝ → ℝ),
      IntegrableOn (fun x : Euclid3P ↦ g (R - 1 + x 0) (x 1) (x 2))
        (unitBox3DOpen : Set Euclid3P) volume →
      boxIntP3 R g = ∫ x in (unitBox3DOpen : Set Euclid3P), g (R - 1 + x 0) (x 1) (x 2) := by
    intro g hg
    rw [integral_unitBox3DOpenP_eq hg, ← integral_shift_box3DP R]
    refine intervalIntegral.integral_congr fun s _ ↦
      intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
    dsimp only [toEuclid3P]; rfl
  rw [heq g1 h1, heq g2 h2, heq (fun r θ z ↦ g1 r θ z + g2 r θ z) (h1.add h2),
    ← integral_add h1 h2]

private lemma sum_three_fderiv_int_eq (R : ℝ) {G : ℝ → ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2))
    (u0 u1 u2 : W1pBoxP) :
    ((∫ x in (unitBox3DOpen : Set Euclid3P),
        fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
          (EuclideanSpace.single 0 (1 : ℝ)) * TauCeti.W1p.value u0 x) +
      (∫ x in (unitBox3DOpen : Set Euclid3P),
        fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
          (EuclideanSpace.single 1 (1 : ℝ)) * TauCeti.W1p.value u1 x)) +
      (∫ x in (unitBox3DOpen : Set Euclid3P),
        fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
          (EuclideanSpace.single 2 (1 : ℝ)) * TauCeti.W1p.value u2 x) =
      boxIntP3 R (fun r θ z ↦
        cylPartialR G r θ z * evalBox3DP R (TauCeti.W1p.value u0) r θ z +
        cylPartialTheta G r θ z * evalBox3DP R (TauCeti.W1p.value u1) r θ z +
        cylPartialZ G r θ z * evalBox3DP R (TauCeti.W1p.value u2) r θ z) := by
  have hd0 : ∀ x : Euclid3P,
      fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
        (EuclideanSpace.single 0 (1 : ℝ)) = cylPartialR G (R - 1 + x 0) (x 1) (x 2) :=
    fun x ↦ by simpa using fderiv_shift3DP_single hG R x 0
  have hd1 : ∀ x : Euclid3P,
      fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
        (EuclideanSpace.single 1 (1 : ℝ)) = cylPartialTheta G (R - 1 + x 0) (x 1) (x 2) :=
    fun x ↦ by simpa using fderiv_shift3DP_single hG R x 1
  have hd2 : ∀ x : Euclid3P,
      fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
        (EuclideanSpace.single 2 (1 : ℝ)) = cylPartialZ G (R - 1 + x 0) (x 1) (x 2) :=
    fun x ↦ by simpa using fderiv_shift3DP_single hG R x 2
  have hint_prod (u : W1pBoxP) (i : Fin 3) {dG : ℝ → ℝ → ℝ → ℝ}
      (hdG : ∀ x : Euclid3P,
        fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
          (EuclideanSpace.single i (1 : ℝ)) = dG (R - 1 + x 0) (x 1) (x 2)) :
      IntegrableOn (fun x : Euclid3P ↦
          dG (R - 1 + x 0) (x 1) (x 2) *
            evalBox3DP R (TauCeti.W1p.value u) (R - 1 + x 0) (x 1) (x 2))
        (unitBox3DOpen : Set Euclid3P) volume := by
    have hbase : IntegrableOn (fun x : Euclid3P ↦
        fderiv ℝ (fun y : Euclid3P ↦ G (R - 1 + y 0) (y 1) (y 2)) x
          (EuclideanSpace.single i (1 : ℝ)) * TauCeti.W1p.value u x)
        (unitBox3DOpen : Set Euclid3P) volume :=
      (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitBox3DOpen
        (((contDiff_shift3DP hG R).continuous_fderiv one_ne_zero).clm_apply
          continuous_const)).integrable_mul (Lp.memLp _)
    refine hbase.congr_fun (fun x _ ↦ ?_) unitBox3DOpen.isOpen.measurableSet
    have hxvec : !₂[R - 1 + x.ofLp 0 - (R - 1), x.ofLp 1, x.ofLp 2] = x := by
      ext k; fin_cases k <;> simp
    dsimp only [evalBox3DP]; rw [hdG x, hxvec]
  rw [coord_fderiv_int_eq R hG u0 0 hd0,
    coord_fderiv_int_eq R hG u1 1 hd1,
    coord_fderiv_int_eq R hG u2 2 hd2,
    boxIntP3_add_open R (hint_prod u0 0 hd0) (hint_prod u1 1 hd1),
    boxIntP3_add_open R ((hint_prod u0 0 hd0).add (hint_prod u1 1 hd1)) (hint_prod u2 2 hd2)]

private lemma div_ibp_box3DP (R : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (V : TauCeti.PDE.SobolevH10Vec unitBox3DOpen)
    (hdivV : (TauCeti.PDE.sobolevDivH10L V : Euclid3P → ℝ) =ᵐ[μBoxP]
      fun x : Euclid3P ↦ f (R - 1 + x 0) (x 1) (x 2))
    {G : ℝ → ℝ → ℝ → ℝ} (hG : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2)) :
    boxIntP3 R (fun r θ z ↦ G r θ z * f r θ z) =
      -(boxIntP3 R (fun r θ z ↦
        cylPartialR G r θ z * evalBox3DP R (TauCeti.W1p.value (V 0 : W1pBoxP)) r θ z +
        cylPartialTheta G r θ z * evalBox3DP R (TauCeti.W1p.value (V 1 : W1pBoxP)) r θ z +
        cylPartialZ G r θ z * evalBox3DP R (TauCeti.W1p.value (V 2 : W1pBoxP)) r θ z)) := by
  have hibp := integral_mul_sobolevDivH10L_unitBox3D (contDiff_shift3DP hG R) V
  have h0 : ∀ s θ z, (toEuclid3P ((s, θ), z)).ofLp 0 = s := fun _ _ _ ↦ rfl
  have h1 : ∀ s θ z, (toEuclid3P ((s, θ), z)).ofLp 1 = θ := fun _ _ _ ↦ rfl
  have h2 : ∀ s θ z, (toEuclid3P ((s, θ), z)).ofLp 2 = z := fun _ _ _ ↦ rfl
  have hL : boxIntP3 R (fun r θ z ↦ G r θ z * f r θ z) =
      ∫ x in (unitBox3DOpen : Set Euclid3P),
        G (R - 1 + x 0) (x 1) (x 2) * (TauCeti.PDE.sobolevDivH10L V : Euclid3P → ℝ) x := by
    have hint_div : IntegrableOn (fun x : Euclid3P ↦
        G (R - 1 + x 0) (x 1) (x 2) * (TauCeti.PDE.sobolevDivH10L V : Euclid3P → ℝ) x)
        (unitBox3DOpen : Set Euclid3P) volume :=
      (memLp_two_of_continuous_of_isBounded bornology_isBounded_unitBox3DOpen
        (contDiff_shift3DP hG R).continuous).integrable_mul (Lp.memLp _)
    have hint_gf : IntegrableOn (fun x : Euclid3P ↦
        G (R - 1 + x 0) (x 1) (x 2) * f (R - 1 + x 0) (x 1) (x 2))
        (unitBox3DOpen : Set Euclid3P) volume :=
      hint_div.congr_fun_ae (hdivV.mono fun x hx ↦ by dsimp only; rw [hx])
    symm
    refine (integral_congr_ae (hdivV.mono fun x hx ↦
      congrArg (G (R - 1 + x 0) (x 1) (x 2) * ·) hx)).trans ?_
    rw [integral_unitBox3DOpenP_eq hint_gf, ← integral_shift_box3DP R]
    refine intervalIntegral.integral_congr fun s _ ↦
      intervalIntegral.integral_congr fun θ _ ↦ intervalIntegral.integral_congr fun z _ ↦ ?_
    simp only [h0, h1, h2]
  rw [hL, hibp, Fin.sum_univ_three, sum_three_fderiv_int_eq R hG _ _ _]

/-- Existence of a 3D Bogovskii vector field `(vr, vθ, vz)` and weak cylindrical partial
derivatives on `(R - 1, R) × (0, 2π) × (0, 1)` for any smooth zero-mean source `f`. -/
theorem exists_bogovskii_box3D_ibp {R B2 : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ f q.1.1 q.1.2 q.2))
    (hmean : boxIntP3 R f = 0)
    (hB2 : bogovskiiBox3DConstP * boxIntP3 R (fun r θ z ↦ f r θ z ^ 2) ≤ B2) :
    ∃ (vr vθ vz dr_vr dθ_vr dz_vr dr_vθ dθ_vθ dz_vθ dr_vz dθ_vz dz_vz : ℝ → ℝ → ℝ → ℝ),
      IsBoxSobolevField R vr B2 ∧ IsBoxSobolevField R vθ B2 ∧ IsBoxSobolevField R vz B2 ∧
      IsBoxSobolevField R dr_vr B2 ∧ IsBoxSobolevField R dθ_vr B2 ∧ IsBoxSobolevField R dz_vr B2 ∧
      IsBoxSobolevField R dr_vθ B2 ∧ IsBoxSobolevField R dθ_vθ B2 ∧ IsBoxSobolevField R dz_vθ B2 ∧
      IsBoxSobolevField R dr_vz B2 ∧ IsBoxSobolevField R dθ_vz B2 ∧ IsBoxSobolevField R dz_vz B2 ∧
      (∀ {G : ℝ → ℝ → ℝ → ℝ}, ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 q.2) →
        boxIntP3 R (fun r θ z ↦ G r θ z * f r θ z) =
          -(boxIntP3 R (fun r θ z ↦
            cylPartialR G r θ z * vr r θ z +
            cylPartialTheta G r θ z * vθ r θ z +
            cylPartialZ G r θ z * vz r θ z))) ∧
      HasBoxIBP R vr dr_vr dθ_vr dz_vr ∧
      HasBoxIBP R vθ dr_vθ dθ_vθ dz_vθ ∧
      HasBoxIBP R vz dr_vz dθ_vz dz_vz := by
  have : IsFiniteMeasure μBoxP :=
    isFiniteMeasure_restrict.mpr bornology_isBounded_unitBox3DOpen.measure_lt_top.ne
  let gf : Euclid3P → ℝ := fun x ↦ f (R - 1 + x 0) (x 1) (x 2)
  have hgf_mem : MemLp gf 2 μBoxP :=
    memLp_two_of_continuous_of_isBounded bornology_isBounded_unitBox3DOpen
      (contDiff_shift3DP hf R).continuous
  let γf : Lp ℝ 2 μBoxP := hgf_mem.toLp gf
  have hγf_mean : ∫ x in (unitBox3DOpen : Set Euclid3P), (γf : Euclid3P → ℝ) x = 0 := by
    rw [integral_congr_ae hgf_mem.coeFn_toLp,
      integral_unitBox3DOpenP_eq (hgf_mem.integrable one_le_two)]
    simpa [gf, integral_shift_box3DP R, toEuclid3P] using hmean
  let V : TauCeti.PDE.SobolevH10Vec unitBox3DOpen := bogovskiiOpBoxP γf
  have hdivV : (TauCeti.PDE.sobolevDivH10L V : Euclid3P → ℝ) =ᵐ[μBoxP] gf := by
    rw [bogovskiiOpBoxP_div γf hγf_mean]; exact hgf_mem.coeFn_toLp
  have hγf_sq : ‖γf‖ ^ 2 = boxIntP3 R (fun r θ z ↦ f r θ z ^ 2) := by
    rw [norm_sq_lp2P, integral_congr_ae (hgf_mem.coeFn_toLp.mono fun x hx ↦ by rw [hx]),
      integral_unitBox3DOpenP_eq hgf_mem.integrable_sq]
    dsimp only [toEuclid3P]
    exact integral_shift_box3DP R (g := fun r θ z ↦ f r θ z ^ 2)
  have hV_le : ‖V‖ ^ 2 ≤ B2 := by
    have hnn : 0 ≤ boxIntP3 R (fun r θ z ↦ f r θ z ^ 2) := by rw [← hγf_sq]; exact sq_nonneg _
    have hc : ‖bogovskiiOpBoxP‖ ^ 2 ≤ bogovskiiBox3DConstP := by
      dsimp only [bogovskiiBox3DConstP]; linarith
    have hop : ‖V‖ ^ 2 ≤ ‖bogovskiiOpBoxP‖ ^ 2 * ‖γf‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (bogovskiiOpBoxP.le_opNorm γf) 2).trans_eq (mul_pow _ _ _)
    calc ‖V‖ ^ 2 ≤ ‖bogovskiiOpBoxP‖ ^ 2 * boxIntP3 R (fun r θ z ↦ f r θ z ^ 2) := by
          rwa [hγf_sq] at hop
      _ ≤ bogovskiiBox3DConstP * boxIntP3 R (fun r θ z ↦ f r θ z ^ 2) :=
          mul_le_mul_of_nonneg_right hc hnn
      _ ≤ B2 := hB2
  have hval_le := norm_w1p_value_sq_le V hV_le
  have hgrad_le := norm_w1pPartialDerivL_sq_le V hV_le
  exact ⟨evalBox3DP R (TauCeti.W1p.value (V 0 : W1pBoxP)),
    evalBox3DP R (TauCeti.W1p.value (V 1 : W1pBoxP)),
    evalBox3DP R (TauCeti.W1p.value (V 2 : W1pBoxP)),
    evalBox3DP R (TauCeti.PDE.w1pPartialDerivL 0 (V 0 : W1pBoxP)),
    evalBox3DP R (TauCeti.PDE.w1pPartialDerivL 1 (V 0 : W1pBoxP)),
    evalBox3DP R (TauCeti.PDE.w1pPartialDerivL 2 (V 0 : W1pBoxP)),
    evalBox3DP R (TauCeti.PDE.w1pPartialDerivL 0 (V 1 : W1pBoxP)),
    evalBox3DP R (TauCeti.PDE.w1pPartialDerivL 1 (V 1 : W1pBoxP)),
    evalBox3DP R (TauCeti.PDE.w1pPartialDerivL 2 (V 1 : W1pBoxP)),
    evalBox3DP R (TauCeti.PDE.w1pPartialDerivL 0 (V 2 : W1pBoxP)),
    evalBox3DP R (TauCeti.PDE.w1pPartialDerivL 1 (V 2 : W1pBoxP)),
    evalBox3DP R (TauCeti.PDE.w1pPartialDerivL 2 (V 2 : W1pBoxP)),
    isBoxSobolevField_evalBox3DP R _ (hval_le 0),
    isBoxSobolevField_evalBox3DP R _ (hval_le 1),
    isBoxSobolevField_evalBox3DP R _ (hval_le 2),
    isBoxSobolevField_evalBox3DP R _ (hgrad_le 0 0),
    isBoxSobolevField_evalBox3DP R _ (hgrad_le 0 1),
    isBoxSobolevField_evalBox3DP R _ (hgrad_le 0 2),
    isBoxSobolevField_evalBox3DP R _ (hgrad_le 1 0),
    isBoxSobolevField_evalBox3DP R _ (hgrad_le 1 1),
    isBoxSobolevField_evalBox3DP R _ (hgrad_le 1 2),
    isBoxSobolevField_evalBox3DP R _ (hgrad_le 2 0),
    isBoxSobolevField_evalBox3DP R _ (hgrad_le 2 1),
    isBoxSobolevField_evalBox3DP R _ (hgrad_le 2 2),
    fun hG ↦ div_ibp_box3DP R V hdivV hG,
    comp_ibp_box3DP R (V 0), comp_ibp_box3DP R (V 1), comp_ibp_box3DP R (V 2)⟩

end BogovskiiBox3DIBP

section BoxIntegralCauchySchwarz

/-- Compactness of the closed 3D coordinate box `boxDomP3 R`. -/
lemma isCompact_boxDomP3 (R : ℝ) : IsCompact (boxDomP3 R) :=
  (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

private lemma integrableOn_of_sq_boxDomP3 (R : ℝ) {w : ℝ → ℝ → ℝ → ℝ}
    (hw_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ w q.1.1 q.1.2 q.2))
    (hw_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ w q.1.1 q.1.2 q.2 ^ 2) (boxDomP3 R) volume) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ w q.1.1 q.1.2 q.2) (boxDomP3 R) volume := by
  have : IsFiniteMeasure (volume.restrict (boxDomP3 R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_boxDomP3 R).measure_lt_top.ne
  exact memLp_one_iff_integrable.1
    (((memLp_two_iff_integrable_sq hw_meas.aestronglyMeasurable).2 hw_sq).mono_exponent one_le_two)

/-- Integrability on `boxDomP3 R` of the product of a continuous function `H` and an
`L²(boxDomP3 R)` function `w`. -/
lemma integrableOn_cont_mul_w_boxDomP3 (R : ℝ) {H w : ℝ → ℝ → ℝ → ℝ}
    (hH : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ H q.1.1 q.1.2 q.2))
    (hw_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ w q.1.1 q.1.2 q.2))
    (hw_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ w q.1.1 q.1.2 q.2 ^ 2) (boxDomP3 R) volume) :
    IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ H q.1.1 q.1.2 q.2 * w q.1.1 q.1.2 q.2)
      (boxDomP3 R) volume := by
  obtain ⟨M, hM⟩ := (isCompact_boxDomP3 R).exists_bound_of_continuousOn hH.continuousOn
  refine ((integrableOn_of_sq_boxDomP3 R hw_meas hw_sq).norm.const_mul (max M 0)).mono'
    ((hH.measurable.mul hw_meas).aestronglyMeasurable) ?_
  rw [ae_restrict_iff' (isCompact_boxDomP3 R).measurableSet]
  refine Filter.Eventually.of_forall fun q hq ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hM q hq).trans (le_max_left M 0)) (abs_nonneg _)

/-- Rewrites the iterated integral `boxIntP3 R g` as a Bochner set integral over `boxDomP3 R`. -/
lemma boxIntP3_eq_setIntegral {R : ℝ} (_hR : 2 ≤ R) {g : ℝ → ℝ → ℝ → ℝ}
    (hg : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2) (boxDomP3 R) volume) :
    boxIntP3 R g = ∫ q in boxDomP3 R, g q.1.1 q.1.2 q.2 := by
  dsimp only [boxIntP3]
  rw [intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc]
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    setIntegral_congr_set Ioc_ae_eq_Icc,
    intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc]
  dsimp only [boxDomP3] at hg ⊢
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hg]
  have hg12 : IntegrableOn (fun p : ℝ × ℝ ↦ ∫ z in Icc (0 : ℝ) 1, g p.1 p.2 z)
      (Icc (R - 1) R ×ˢ Icc (0 : ℝ) (2 * Real.pi)) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hg
    exact hg.integral_prod_left
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hg12]

/-- Binary additivity of `boxIntP3 R` for integrable functions on `boxDomP3 R`. -/
lemma boxIntP3_add {R : ℝ} (hR : 2 ≤ R) {g₁ g₂ : ℝ → ℝ → ℝ → ℝ}
    (hg₁ : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₁ q.1.1 q.1.2 q.2) (boxDomP3 R) volume)
    (hg₂ : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₂ q.1.1 q.1.2 q.2) (boxDomP3 R) volume) :
    boxIntP3 R (fun r θ z ↦ g₁ r θ z + g₂ r θ z) = boxIntP3 R g₁ + boxIntP3 R g₂ := by
  rw [boxIntP3_eq_setIntegral hR (hg₁.add hg₂), boxIntP3_eq_setIntegral hR hg₁,
    boxIntP3_eq_setIntegral hR hg₂, integral_add hg₁ hg₂]

/-- Five-term additivity of `boxIntP3 R` for integrable functions on `boxDomP3 R`. -/
lemma boxIntP3_add5 {R : ℝ} (hR : 2 ≤ R) {g₁ g₂ g₃ g₄ g₅ : ℝ → ℝ → ℝ → ℝ}
    (hi1 : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₁ q.1.1 q.1.2 q.2) (boxDomP3 R) volume)
    (hi2 : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₂ q.1.1 q.1.2 q.2) (boxDomP3 R) volume)
    (hi3 : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₃ q.1.1 q.1.2 q.2) (boxDomP3 R) volume)
    (hi4 : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₄ q.1.1 q.1.2 q.2) (boxDomP3 R) volume)
    (hi5 : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₅ q.1.1 q.1.2 q.2) (boxDomP3 R) volume) :
    boxIntP3 R (fun r θ z ↦ g₁ r θ z + g₂ r θ z + g₃ r θ z + g₄ r θ z + g₅ r θ z) =
      boxIntP3 R g₁ + boxIntP3 R g₂ + boxIntP3 R g₃ + boxIntP3 R g₄ + boxIntP3 R g₅ := by
  rw [boxIntP3_add hR (((hi1.add hi2).add hi3).add hi4) hi5,
    boxIntP3_add hR ((hi1.add hi2).add hi3) hi4,
    boxIntP3_add hR (hi1.add hi2) hi3, boxIntP3_add hR hi1 hi2]

/-- Pointwise congruence on `boxDomP3 R` implies equality of `boxIntP3 R`. -/
lemma boxIntP3_congr_on {R : ℝ} {g₁ g₂ : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      g₁ r θ z = g₂ r θ z) :
    boxIntP3 R g₁ = boxIntP3 R g₂ := by
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le (by linarith)] at hr
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le (by positivity)] at hθ
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le zero_le_one] at hz; exact h r hr θ hθ z hz

private lemma setIntegral_boxDomP3_abs_mul_le (R : ℝ) {F G : (ℝ × ℝ) × ℝ → ℝ}
    (hFG : IntegrableOn (fun q ↦ |F q| * |G q|) (boxDomP3 R) volume)
    (hF2 : IntegrableOn (fun q ↦ F q ^ 2) (boxDomP3 R) volume)
    (hG2 : IntegrableOn (fun q ↦ G q ^ 2) (boxDomP3 R) volume) :
    ∫ q in boxDomP3 R, |F q| * |G q| ≤
      Real.sqrt (∫ q in boxDomP3 R, F q ^ 2) * Real.sqrt (∫ q in boxDomP3 R, G q ^ 2) := by
  let If := ∫ q in boxDomP3 R, F q ^ 2
  let Ig := ∫ q in boxDomP3 R, G q ^ 2
  have hIf_nn : 0 ≤ If := setIntegral_nonneg (isCompact_boxDomP3 R).measurableSet
    fun q _ ↦ sq_nonneg (F q)
  have hIg_nn : 0 ≤ Ig := setIntegral_nonneg (isCompact_boxDomP3 R).measurableSet
    fun q _ ↦ sq_nonneg (G q)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set den : ℝ := Real.sqrt If + Real.sqrt Ig + 1
  have hden_pos : 0 < den := by positivity
  set ε' : ℝ := min 1 (ε / den)
  have hε'_pos : 0 < ε' := lt_min zero_lt_one (div_pos hε hden_pos)
  set A : ℝ := Real.sqrt If + ε'
  set B : ℝ := Real.sqrt Ig + ε'
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := by positivity
  have hpt : ∀ q ∈ boxDomP3 R,
      2 * (|F q| * |G q|) ≤ (B / A) * F q ^ 2 + (A / B) * G q ^ 2 := fun q _ ↦ by
    have hsq_nn : 0 ≤ (B * |F q| - A * |G q|) ^ 2 / (A * B) :=
      div_nonneg (sq_nonneg _) (mul_pos hA_pos hB_pos).le
    have hsq_id : (B * |F q| - A * |G q|) ^ 2 / (A * B) =
        (B / A) * F q ^ 2 + (A / B) * G q ^ 2 - 2 * (|F q| * |G q|) := by
      rw [← sq_abs (F q), ← sq_abs (G q)]; field_simp [hA_pos.ne', hB_pos.ne']; ring
    linarith
  have hmono := setIntegral_mono_on (hFG.const_mul 2)
    ((hF2.const_mul (B / A)).add (hG2.const_mul (A / B)))
    (isCompact_boxDomP3 R).measurableSet hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add (hF2.const_mul (B / A)) (hG2.const_mul (A / B)),
    integral_const_mul, integral_const_mul] at hmono
  have hIf_le : If ≤ A ^ 2 :=
    (Real.sq_sqrt hIf_nn).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2)
  have hIg_le : Ig ≤ B ^ 2 :=
    (Real.sq_sqrt hIg_nn).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2)
  have h1 : (B / A) * If ≤ A * B :=
    (mul_le_mul_of_nonneg_left hIf_le (by positivity)).trans_eq (by field_simp [hA_pos.ne'])
  have h2 : (A / B) * Ig ≤ A * B :=
    (mul_le_mul_of_nonneg_left hIg_le (by positivity)).trans_eq (by field_simp [hB_pos.ne'])
  have hAB1 : A * B =
      Real.sqrt If * Real.sqrt Ig + ε' * (Real.sqrt If + Real.sqrt Ig + ε') := by
    dsimp [A, B]; ring
  have hAB2 : ε' * (Real.sqrt If + Real.sqrt Ig + ε') ≤ ε' * den := by
    dsimp [den]; gcongr; exact min_le_left _ _
  have hAB3 : ε' * den ≤ ε := (le_div_iff₀ hden_pos).mp (min_le_right _ _)
  linarith

private lemma abs_boxIntP3_mul_le {R C₁ C₂ : ℝ} (hR : 2 ≤ R) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    {H W w : ℝ → ℝ → ℝ → ℝ}
    (hH : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ H q.1.1 q.1.2 q.2))
    (hW : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ W q.1.1 q.1.2 q.2))
    (hw_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ w q.1.1 q.1.2 q.2))
    (hw_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ w q.1.1 q.1.2 q.2 ^ 2) (boxDomP3 R) volume)
    (hW_nn : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      0 ≤ W r θ z)
    (hHW : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      |H r θ z| ≤ C₁ * Real.sqrt (W r θ z) + C₂) :
    |boxIntP3 R (fun r θ z ↦ H r θ z * w r θ z)| ≤
      (C₁ * Real.sqrt 2 * R ^ (-(1 : ℝ) / 2) *
          Real.sqrt (boxIntP3 R (fun r θ z ↦ W r θ z * r)) +
        C₂ * Real.sqrt (2 * Real.pi)) *
        Real.sqrt (boxIntP3 R (fun r θ z ↦ w r θ z ^ 2)) := by
  have hR_pos : 0 < R := by linarith
  have hint_Hw := integrableOn_cont_mul_w_boxDomP3 R hH hw_meas hw_sq
  have hw_abs_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ |w q.1.1 q.1.2 q.2|) := by
    simpa only [Real.norm_eq_abs] using hw_meas.norm
  have hw_abs_sq : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ |w q.1.1 q.1.2 q.2| ^ 2)
      (boxDomP3 R) volume :=
    hw_sq.congr_fun (fun q _ ↦ (sq_abs _).symm) (isCompact_boxDomP3 R).measurableSet
  have hint_sw_abs : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦
      |Real.sqrt (W q.1.1 q.1.2 q.2)| * |w q.1.1 q.1.2 q.2|) (boxDomP3 R) volume :=
    (integrableOn_cont_mul_w_boxDomP3 R (H := fun r θ z ↦ Real.sqrt (W r θ z))
      (w := fun r θ z ↦ |w r θ z|) hW.sqrt hw_abs_meas hw_abs_sq).congr_fun
      (fun q _ ↦ by dsimp only; rw [abs_of_nonneg (Real.sqrt_nonneg _)])
      (isCompact_boxDomP3 R).measurableSet
  have hint_1w : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ |(1 : ℝ)| * |w q.1.1 q.1.2 q.2|)
      (boxDomP3 R) volume :=
    integrableOn_cont_mul_w_boxDomP3 R (H := fun _ _ _ ↦ |(1 : ℝ)|)
      (w := fun r θ z ↦ |w r θ z|) continuous_const hw_abs_meas hw_abs_sq
  have hint_W : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ W q.1.1 q.1.2 q.2) (boxDomP3 R) volume :=
    hW.continuousOn.integrableOn_compact (isCompact_boxDomP3 R)
  have hint_Wr : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ W q.1.1 q.1.2 q.2 * q.1.1)
      (boxDomP3 R) volume :=
    (hW.mul continuous_fst1P).continuousOn.integrableOn_compact (isCompact_boxDomP3 R)
  have hint_1 : IntegrableOn (fun _ : (ℝ × ℝ) × ℝ ↦ (1 : ℝ) ^ 2) (boxDomP3 R) volume :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_boxDomP3 R)
  rw [boxIntP3_eq_setIntegral hR hint_Hw]
  have habs_le : |∫ q in boxDomP3 R, H q.1.1 q.1.2 q.2 * w q.1.1 q.1.2 q.2| ≤
      C₁ * (∫ q in boxDomP3 R, |Real.sqrt (W q.1.1 q.1.2 q.2)| * |w q.1.1 q.1.2 q.2|) +
        C₂ * (∫ q in boxDomP3 R, |(1 : ℝ)| * |w q.1.1 q.1.2 q.2|) := by
    calc _ ≤ ∫ q in boxDomP3 R, |H q.1.1 q.1.2 q.2 * w q.1.1 q.1.2 q.2| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ q in boxDomP3 R,
            (C₁ * (|Real.sqrt (W q.1.1 q.1.2 q.2)| * |w q.1.1 q.1.2 q.2|) +
              C₂ * (|(1 : ℝ)| * |w q.1.1 q.1.2 q.2|)) := by
          refine setIntegral_mono_on hint_Hw.abs
            ((hint_sw_abs.const_mul C₁).add (hint_1w.const_mul C₂))
            (isCompact_boxDomP3 R).measurableSet fun q hq ↦ ?_
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_one, one_mul]
          have h1 := hHW q.1.1 hq.1.1 q.1.2 hq.1.2 q.2 hq.2
          nlinarith [abs_nonneg (w q.1.1 q.1.2 q.2)]
      _ = _ := by
          rw [integral_add (hint_sw_abs.const_mul C₁) (hint_1w.const_mul C₂),
            integral_const_mul, integral_const_mul]
  have hcs1 := setIntegral_boxDomP3_abs_mul_le R hint_sw_abs
    (hint_W.congr_fun (fun q hq ↦ (Real.sq_sqrt (hW_nn q.1.1 hq.1.1 q.1.2 hq.1.2 q.2 hq.2)).symm)
      (isCompact_boxDomP3 R).measurableSet) hw_sq
  have hW_sq_eq : ∫ q in boxDomP3 R, Real.sqrt (W q.1.1 q.1.2 q.2) ^ 2 =
      ∫ q in boxDomP3 R, W q.1.1 q.1.2 q.2 :=
    setIntegral_congr_fun (isCompact_boxDomP3 R).measurableSet fun q hq ↦
      Real.sq_sqrt (hW_nn q.1.1 hq.1.1 q.1.2 hq.1.2 q.2 hq.2)
  rw [hW_sq_eq] at hcs1
  have hcs2 := setIntegral_boxDomP3_abs_mul_le R hint_1w hint_1 hw_sq
  have hW_le_Wr : ∫ q in boxDomP3 R, W q.1.1 q.1.2 q.2 ≤
      (2 * R⁻¹) * boxIntP3 R (fun r θ z ↦ W r θ z * r) := by
    rw [boxIntP3_eq_setIntegral hR hint_Wr, ← integral_const_mul]
    refine setIntegral_mono_on hint_W (hint_Wr.const_mul (2 * R⁻¹))
      (isCompact_boxDomP3 R).measurableSet fun q hq ↦ ?_
    have hr_half : R / 2 ≤ q.1.1 := by linarith [hq.1.1.1]
    have hW0 : 0 ≤ W q.1.1 q.1.2 q.2 := hW_nn q.1.1 hq.1.1 q.1.2 hq.1.2 q.2 hq.2
    have h1 : 1 ≤ (2 * R⁻¹) * q.1.1 := by
      have : R * R⁻¹ = 1 := mul_inv_cancel₀ hR_pos.ne'; nlinarith
    nlinarith
  have hsqrt_W : Real.sqrt (∫ q in boxDomP3 R, W q.1.1 q.1.2 q.2) ≤
      Real.sqrt 2 * R ^ (-(1 : ℝ) / 2) * Real.sqrt (boxIntP3 R (fun r θ z ↦ W r θ z * r)) := by
    have hWr_nn : 0 ≤ boxIntP3 R (fun r θ z ↦ W r θ z * r) := by
      rw [boxIntP3_eq_setIntegral hR hint_Wr]
      exact setIntegral_nonneg (isCompact_boxDomP3 R).measurableSet fun q hq ↦
        mul_nonneg (hW_nn q.1.1 hq.1.1 q.1.2 hq.1.2 q.2 hq.2) (by linarith [hq.1.1.1])
    calc _ ≤ Real.sqrt ((2 * R⁻¹) * boxIntP3 R (fun r θ z ↦ W r θ z * r)) :=
          Real.sqrt_le_sqrt hW_le_Wr
      _ = Real.sqrt 2 * Real.sqrt R⁻¹ * Real.sqrt (boxIntP3 R (fun r θ z ↦ W r θ z * r)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
      _ = _ := by
          rw [Real.sqrt_inv, Real.sqrt_eq_rpow R, ← Real.rpow_neg hR_pos.le, neg_div]
  have hone_eq : ∫ q in boxDomP3 R, (1 : ℝ) ^ 2 = 2 * Real.pi := by
    rw [← boxIntP3_eq_setIntegral hR (g := fun _ _ _ ↦ (1 : ℝ) ^ 2) hint_1]; dsimp only [boxIntP3]
    simp only [one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]; ring
  rw [← boxIntP3_eq_setIntegral hR (g := fun r θ z ↦ w r θ z ^ 2) hw_sq] at hcs1 hcs2
  rw [hone_eq] at hcs2
  have hw_nn : 0 ≤ Real.sqrt (boxIntP3 R (fun r θ z ↦ w r θ z ^ 2)) := Real.sqrt_nonneg _
  have hterm1 : C₁ * (∫ q in boxDomP3 R, |Real.sqrt (W q.1.1 q.1.2 q.2)| * |w q.1.1 q.1.2 q.2|) ≤
      C₁ * Real.sqrt 2 * R ^ (-(1 : ℝ) / 2) *
        Real.sqrt (boxIntP3 R (fun r θ z ↦ W r θ z * r)) *
        Real.sqrt (boxIntP3 R (fun r θ z ↦ w r θ z ^ 2)) :=
    (mul_le_mul_of_nonneg_left (hcs1.trans (mul_le_mul_of_nonneg_right hsqrt_W hw_nn)) hC₁).trans_eq
      (by ring)
  have hterm2 : C₂ * (∫ q in boxDomP3 R, |(1 : ℝ)| * |w q.1.1 q.1.2 q.2|) ≤
      C₂ * Real.sqrt (2 * Real.pi) * Real.sqrt (boxIntP3 R (fun r θ z ↦ w r θ z ^ 2)) :=
    (mul_le_mul_of_nonneg_left hcs2 hC₂).trans_eq (mul_assoc _ _ _).symm
  linarith

/-- Box Cauchy--Schwarz estimate for a factor `H` bounded pointwise by
`K₁ R √W + K₂ R⁻¹` paired with a Sobolev field `w` of `L²` norm at most `B`. -/
lemma abs_boxIntP3_mul_le_of_linear_R_invR {R K₁ K₂ B E : ℝ}
    (hR : 2 ≤ R) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hB : 0 ≤ B)
    {H W w : ℝ → ℝ → ℝ → ℝ}
    (hH : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ H q.1.1 q.1.2 q.2))
    (hW : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ W q.1.1 q.1.2 q.2))
    (hw : IsBoxSobolevField R w (B ^ 2))
    (hW_nn : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      0 ≤ W r θ z)
    (hW_le_E : Real.sqrt (boxIntP3 R (fun r θ z ↦ W r θ z * r)) ≤ Real.sqrt E)
    (hHW : ∀ r ∈ Icc (R - 1) R, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Icc (0 : ℝ) 1,
      |H r θ z| ≤ K₁ * R * Real.sqrt (W r θ z) + K₂ * R⁻¹) :
    |boxIntP3 R (fun r θ z ↦ H r θ z * w r θ z)| ≤
      (K₁ * Real.sqrt 2 * B) * R ^ ((1 : ℝ) / 2) * Real.sqrt E +
        (K₂ * Real.sqrt (2 * Real.pi) * B) * R⁻¹ := by
  have hR_pos : 0 < R := by linarith
  have hbnd := abs_boxIntP3_mul_le hR (by positivity : 0 ≤ K₁ * R) (by positivity : 0 ≤ K₂ * R⁻¹)
    hH hW hw.1 hw.2.1 hW_nn hHW
  have hw_sqrt : Real.sqrt (boxIntP3 R (fun r θ z ↦ w r θ z ^ 2)) ≤ B :=
    (Real.sqrt_le_sqrt hw.2.2).trans_eq (Real.sqrt_sq hB)
  have hrpow : R * R ^ (-(1 : ℝ) / 2) = R ^ ((1 : ℝ) / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one R]
    rw [← Real.rpow_add hR_pos]; norm_num
  have h1 : K₁ * R * Real.sqrt 2 * R ^ (-(1 : ℝ) / 2) *
      Real.sqrt (boxIntP3 R (fun r θ z ↦ W r θ z * r)) *
      Real.sqrt (boxIntP3 R (fun r θ z ↦ w r θ z ^ 2)) ≤
      (K₁ * Real.sqrt 2 * B) * R ^ ((1 : ℝ) / 2) * Real.sqrt E := by
    have hrew : K₁ * R * Real.sqrt 2 * R ^ (-(1 : ℝ) / 2) *
        Real.sqrt (boxIntP3 R (fun r θ z ↦ W r θ z * r)) *
        Real.sqrt (boxIntP3 R (fun r θ z ↦ w r θ z ^ 2)) =
        K₁ * (R * R ^ (-(1 : ℝ) / 2)) * Real.sqrt 2 *
          Real.sqrt (boxIntP3 R (fun r θ z ↦ W r θ z * r)) *
          Real.sqrt (boxIntP3 R (fun r θ z ↦ w r θ z ^ 2)) := by ring
    calc _ = _ := hrew
      _ ≤ K₁ * (R * R ^ (-(1 : ℝ) / 2)) * Real.sqrt 2 * Real.sqrt E * B := by gcongr
      _ = _ := by rw [hrpow]; ring
  have h2 : K₂ * R⁻¹ * Real.sqrt (2 * Real.pi) *
      Real.sqrt (boxIntP3 R (fun r θ z ↦ w r θ z ^ 2)) ≤
      (K₂ * Real.sqrt (2 * Real.pi) * B) * R⁻¹ := by
    calc _ ≤ K₂ * R⁻¹ * Real.sqrt (2 * Real.pi) * B := by gcongr
      _ = _ := by ring
  linarith

end BoxIntegralCauchySchwarz

end Papers.arxiv_2212_05809
