module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Polychrou, "Solutions of the
   Sinh-Gordon and Sine-Gordon equations and applications", arXiv:2212.09546,
   https://arxiv.org/abs/2212.09546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09546.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Isothermal Harmonic Maps, Hopf Differentials, and Poincaré Upper Half-Plane

This module formalizes the isothermal harmonic-map tension, Hopf differential criterion
(Proposition 1), normalized Hopf coordinates, pullback
curvature `-1`, and Poincaré upper half-plane geometry for Section 2
of Giannis Polychrou, *Solutions of the Sinh-Gordon and sine-Gordon equations and applications*
(`arXiv:2212.09546`):

1. **Isothermal harmonic maps, Hopf differentials, and Poincaré upper half-plane**:
   `isothermalTension`, `IsIsothermalHarmonicMapOn`, real-component tension decompositions
   `isothermalTension_eq_zero_iff_real` and `isothermalTension_poincareConformalExp_eq_zero_iff`,
   `isothermalHopfDiff`, `CorrespondsToSinhGordonOn`, `SolvesCharacteristicPDEOn`, and the
   Poincaré upper half-plane metric `poincareUpperHalfPlaneMetric` with verified Levi-Civita
   sectional curvature `-1`.
2. **Hopf differential holomorphicity criterion (Proposition 1)**:
   `planarWirtingerDerivBar_isothermalHopfDiff` proving
   `∂_{\bar z} Λ = e^{F(u)} (conj(∂_{\bar z} u) τ(u) + ∂_z u conj(τ(u)))`, yielding necessity
   unconditionally and sufficiency whenever `‖∂_z u‖² ≠ ‖∂_{\bar z} u‖²`, together with
   `isIsothermalHarmonicMapOn_of_normalizedHopf_corresponds` for normalized Hopf coordinates
   (`Λ = 1`, Eq. `\label{Hopfnew}`) and Brioschi's orthogonal curvature identity `-1` for the
   pullback metric `4 cosh² w dx² + 4 sinh² w dy²`.

## Main declarations

- `isothermalTension`, `IsIsothermalHarmonicMapOn`, `isothermalTension_eq_zero_iff_real`,
  `isothermalTension_poincareConformalExp_eq_zero_iff`, `isothermalHopfDiff`,
  `CorrespondsToSinhGordonOn`, `SolvesCharacteristicPDEOn`.
- `poincareUpperHalfPlaneSet`, `poincareUpperHalfPlaneOpens`, `poincareConformalExp`,
  `poincareUpperHalfPlaneMetric`, `sectionalCurvature_poincareUpperHalfPlane`.
- `planarWirtingerDerivBar_isothermalHopfDiff`,
  `IsIsothermalHarmonicMapOn.planarWirtingerDerivBar_isothermalHopfDiff_eq_zero`,
  `isIsothermalHarmonicMapOn_of_planarWirtingerDerivBar_isothermalHopfDiff_eq_zero`,
  `isIsothermalHarmonicMapOn_of_normalizedHopf_corresponds`, `orthogonalCurvature2D`,
  `sinhGordonPullbackCurvature_eq_neg_one`.

## Source correspondence

- `arXiv:2212.09546`, Section 2:
  - Eq. `\label{targetconf}` & isothermal tension: `isothermalTension`, `IsIsothermalHarmonicMapOn`,
    `isothermalTension_eq_zero_iff_real`.
  - Eq. `\label{eq:Hopf_theorem}` & Proposition 1 (`\label{prop:Hopf}`, Eq. `\label{eq:Hopf}`):
    `isothermalHopfDiff`, `planarWirtingerDerivBar_isothermalHopfDiff`,
    `IsIsothermalHarmonicMapOn.planarWirtingerDerivBar_isothermalHopfDiff_eq_zero`,
    `isIsothermalHarmonicMapOn_of_planarWirtingerDerivBar_isothermalHopfDiff_eq_zero`.
  - Normalized coordinates Eq. `\label{Hopfnew}` & Beltrami correspondence:
    `CorrespondsToSinhGordonOn`, `isIsothermalHarmonicMapOn_of_normalizedHopf_corresponds`,
    `sinhGordonPullbackCurvature_eq_neg_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_09546

open Bundle Complex Filter MeasureTheory Set TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace Interval Laplacian Manifold Topology

/-! ### 1. Isothermal Harmonic Maps, Hopf Differentials, and Beltrami Correspondence -/

section IsothermalHarmonicMaps

/-- Pointwise isothermal harmonic-map tension quantity
`∂_{\bar z} (∂_z u)(z) + (∂_w F)(u(z)) * ∂_z u(z) * ∂_{\bar z} u(z)` for a planar map `u : ℂ → ℂ`
into a target surface equipped with conformal metric `e^{F(w)} |dw|²`. -/
noncomputable def isothermalTension (F : ℂ → ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  planarWirtingerDerivBar (planarWirtingerDeriv u) z +
    planarWirtingerDeriv (fun w ↦ (F w : ℂ)) (u z) *
      planarWirtingerDeriv u z * planarWirtingerDerivBar u z

lemma isothermalTension_def (F : ℂ → ℝ) (u : ℂ → ℂ) :
    isothermalTension F u = fun z ↦
      planarWirtingerDerivBar (planarWirtingerDeriv u) z +
        planarWirtingerDeriv (fun w ↦ (F w : ℂ)) (u z) *
          planarWirtingerDeriv u z * planarWirtingerDerivBar u z := rfl

@[grind =] lemma isothermalTension_apply (F : ℂ → ℝ) (u : ℂ → ℂ) (z : ℂ) :
    isothermalTension F u z =
      planarWirtingerDerivBar (planarWirtingerDeriv u) z +
        planarWirtingerDeriv (fun w ↦ (F w : ℂ)) (u z) *
          planarWirtingerDeriv u z * planarWirtingerDerivBar u z := rfl

@[simp] lemma isothermalTension_const_right (F : ℂ → ℝ) (c z : ℂ) :
    isothermalTension F (fun _ ↦ c) z = 0 := by
  have h0 : planarWirtingerDeriv (fun _ : ℂ ↦ c) = fun _ ↦ 0 :=
    funext (planarWirtingerDeriv_const c)
  rw [isothermalTension_apply, h0, planarWirtingerDerivBar_const]; ring

@[simp] lemma isothermalTension_const_left (c : ℝ) (u : ℂ → ℂ) (z : ℂ) :
    isothermalTension (fun _ ↦ c) u z = planarWirtingerDerivBar (planarWirtingerDeriv u) z := by
  rw [isothermalTension_apply, planarWirtingerDeriv_const]; ring

/-- Real-component equivalence for `isothermalTension F u z = 0` with `R = re ∘ u` and
`S = im ∘ u`. -/
theorem isothermalTension_eq_zero_iff_real {F : ℂ → ℝ} {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hF : DifferentiableAt ℝ F (u z)) :
    isothermalTension F u z = 0 ↔
      let R : ℂ → ℝ := fun w ↦ (u w).re
      let S : ℂ → ℝ := fun w ↦ (u w).im
      Δ R z + 2⁻¹ * partialX F (u z) *
          (partialX R z ^ 2 + partialY R z ^ 2 - partialX S z ^ 2 - partialY S z ^ 2) +
        partialY F (u z) * (partialX R z * partialX S z + partialY R z * partialY S z) = 0 ∧
      Δ S z + 2⁻¹ * partialY F (u z) *
          (partialX S z ^ 2 + partialY S z ^ 2 - partialX R z ^ 2 - partialY R z ^ 2) +
        partialX F (u z) * (partialX R z * partialX S z + partialY R z * partialY S z) = 0 := by
  dsimp only
  let R : ℂ → ℝ := fun w ↦ (u w).re
  let S : ℂ → ℝ := fun w ↦ (u w).im
  have hud : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  have hRd : DifferentiableAt ℝ R z := reCLM.differentiableAt.comp z hud
  have hSd : DifferentiableAt ℝ S z := imCLM.differentiableAt.comp z hud
  have hR2 : ContDiffAt ℝ 2 R z := reCLM.contDiff.contDiffAt.comp z hu
  have hS2 : ContDiffAt ℝ 2 S z := imCLM.contDiff.contDiffAt.comp z hu
  have hu_eq : u = fun w ↦ (R w : ℂ) + (S w : ℂ) * I := funext fun w ↦ (re_add_im (u w)).symm
  have hRx : partialX u z = ↑(partialX R z) + ↑(partialX S z) * I := by
    rw [partialX_eq_deriv hud, partialX_eq_deriv hRd, partialX_eq_deriv hSd]
    have hγ : DifferentiableAt ℝ (fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * I) z.re :=
      ((ofRealCLM.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * I)).differentiableAt
    have hRd_pt : DifferentiableAt ℝ R ((z.re : ℂ) + (z.im : ℂ) * I) := by rwa [re_add_im]
    have hSd_pt : DifferentiableAt ℝ S ((z.re : ℂ) + (z.im : ℂ) * I) := by rwa [re_add_im]
    have hdR : DifferentiableAt ℝ (fun x : ℝ ↦ R ((x : ℂ) + (z.im : ℂ) * I)) z.re :=
      DifferentiableAt.comp (g := R) z.re hRd_pt hγ
    have hdS : DifferentiableAt ℝ (fun x : ℝ ↦ S ((x : ℂ) + (z.im : ℂ) * I)) z.re :=
      DifferentiableAt.comp (g := S) z.re hSd_pt hγ
    have hcomp : (fun x : ℝ ↦ u ((x : ℂ) + (z.im : ℂ) * I)) =
        fun x : ℝ ↦ (R ((x : ℂ) + (z.im : ℂ) * I) : ℂ) +
          (S ((x : ℂ) + (z.im : ℂ) * I) : ℂ) * I := funext fun x ↦ (re_add_im _).symm
    rw [hcomp]
    exact (((ofRealCLM.hasFDerivAt.comp_hasDerivAt z.re hdR.hasDerivAt).add
      ((ofRealCLM.hasFDerivAt.comp_hasDerivAt z.re hdS.hasDerivAt).mul_const I)).deriv)
  have hRy : partialY u z = ↑(partialY R z) + ↑(partialY S z) * I := by
    rw [partialY_eq_deriv hud, partialY_eq_deriv hRd, partialY_eq_deriv hSd]
    have hy : HasDerivAt (fun y : ℝ ↦ (z.re : ℂ) + (y : ℂ) * I) I z.im := by
      simpa using ((ofRealCLM.hasDerivAt (x := z.im)).mul_const I).const_add (z.re : ℂ)
    have hRd_pt : DifferentiableAt ℝ R ((z.re : ℂ) + (z.im : ℂ) * I) := by rwa [re_add_im]
    have hSd_pt : DifferentiableAt ℝ S ((z.re : ℂ) + (z.im : ℂ) * I) := by rwa [re_add_im]
    have hdR : DifferentiableAt ℝ (fun y : ℝ ↦ R ((z.re : ℂ) + (y : ℂ) * I)) z.im :=
      DifferentiableAt.comp (g := R) z.im hRd_pt hy.differentiableAt
    have hdS : DifferentiableAt ℝ (fun y : ℝ ↦ S ((z.re : ℂ) + (y : ℂ) * I)) z.im :=
      DifferentiableAt.comp (g := S) z.im hSd_pt hy.differentiableAt
    have hcomp : (fun y : ℝ ↦ u ((z.re : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ (R ((z.re : ℂ) + (y : ℂ) * I) : ℂ) +
          (S ((z.re : ℂ) + (y : ℂ) * I) : ℂ) * I := funext fun y ↦ (re_add_im _).symm
    rw [hcomp]
    exact (((ofRealCLM.hasFDerivAt.comp_hasDerivAt z.im hdR.hasDerivAt).add
      ((ofRealCLM.hasFDerivAt.comp_hasDerivAt z.im hdS.hasDerivAt).mul_const I)).deriv)
  have hlap_u : Δ u z = ↑(Δ R z) + ↑(Δ S z) * I := by
    have hR_c : ContDiffAt ℝ 2 (fun w ↦ (R w : ℂ)) z := ofRealCLM.contDiff.contDiffAt.comp z hR2
    have hS_c : ContDiffAt ℝ 2 (fun w ↦ (S w : ℂ) * I) z :=
      (ofRealCLM.contDiff.contDiffAt.comp z hS2).mul contDiffAt_const
    have h2 : (fun w ↦ (S w : ℂ) * I) =
        ((ContinuousLinearMap.mul ℝ ℂ).flip I ∘L ofRealCLM) ∘ S := by
      ext w; simp [mul_comm]
    rw [hu_eq]
    change Δ ((fun w ↦ (R w : ℂ)) + (fun w ↦ (S w : ℂ) * I)) z = _
    rw [hR_c.laplacian_add hS_c, laplacian_ofReal_comp hR2, h2, hS2.laplacian_CLM_comp_left]
    simp [mul_comm]
  rw [isothermalTension_apply, planarWirtingerDerivBar_planarWirtingerDeriv hu, hlap_u,
    planarWirtingerDeriv_ofReal_comp hF, planarWirtingerDeriv_eq_partial,
    planarWirtingerDerivBar_eq_partial, hRx, hRy, Complex.ext_iff]
  simp only [add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
    inv_re, inv_im, re_ofNat, im_ofNat, normSq_ofNat, zero_re, zero_im]
  norm_num
  constructor
  · intro ⟨hre, him⟩
    constructor <;> linarith
  · intro ⟨h1, h2⟩
    constructor <;> linarith

/-- Classical isothermal harmonic-map predicate for `u : ℂ → ℂ` mapping an open planar domain
`Ω ⊆ ℂ` into an open target chart `V ⊆ ℂ` carrying isothermal metric `e^{F(w)} |dw|²`. -/
def IsIsothermalHarmonicMapOn (Ω V : Set ℂ) (F : ℂ → ℝ) (u : ℂ → ℂ) : Prop :=
  IsOpen Ω ∧ IsOpen V ∧ Set.MapsTo u Ω V ∧ ContDiffOn ℝ 2 u Ω ∧ ContDiffOn ℝ 1 F V ∧
    ∀ z ∈ Ω, isothermalTension F u z = 0

lemma isIsothermalHarmonicMapOn_def (Ω V : Set ℂ) (F : ℂ → ℝ) (u : ℂ → ℂ) :
    IsIsothermalHarmonicMapOn Ω V F u ↔
      IsOpen Ω ∧ IsOpen V ∧ Set.MapsTo u Ω V ∧ ContDiffOn ℝ 2 u Ω ∧ ContDiffOn ℝ 1 F V ∧
        ∀ z ∈ Ω, isothermalTension F u z = 0 := Iff.rfl

@[simp, grind =] lemma isIsothermalHarmonicMapOn_iff {Ω V : Set ℂ} {F : ℂ → ℝ} {u : ℂ → ℂ} :
    IsIsothermalHarmonicMapOn Ω V F u ↔
      IsOpen Ω ∧ IsOpen V ∧ Set.MapsTo u Ω V ∧ ContDiffOn ℝ 2 u Ω ∧ ContDiffOn ℝ 1 F V ∧
        ∀ z ∈ Ω, isothermalTension F u z = 0 := Iff.rfl

/-- Restriction of an isothermal harmonic map to an open subdomain `Ω' ⊆ Ω`. -/
theorem IsIsothermalHarmonicMapOn.mono_domain {Ω' Ω V : Set ℂ} {F : ℂ → ℝ} {u : ℂ → ℂ}
    (hu : IsIsothermalHarmonicMapOn Ω V F u) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsIsothermalHarmonicMapOn Ω' V F u :=
  ⟨hΩ', hu.2.1, hu.2.2.1.mono_left hsub, hu.2.2.2.1.mono hsub, hu.2.2.2.2.1,
    fun z hz ↦ hu.2.2.2.2.2 z (hsub hz)⟩

/-- Every holomorphic (`C²` complex-differentiable) map `u : Ω → V` into a `C¹` isothermal target
`(V, e^F |dw|²)` is harmonic. -/
theorem isIsothermalHarmonicMapOn_of_differentiableOn {Ω V : Set ℂ} {F : ℂ → ℝ} {u : ℂ → ℂ}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hmaps : Set.MapsTo u Ω V) (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_hol : DifferentiableOn ℂ u Ω) (hF : ContDiffOn ℝ 1 F V) :
    IsIsothermalHarmonicMapOn Ω V F u := by
  refine ⟨hΩ, hV, hmaps, hu_cd, hF, fun z hz ↦ ?_⟩
  have hmem : Ω ∈ 𝓝 z := hΩ.mem_nhds hz
  have huz : DifferentiableAt ℂ u z := hu_hol.differentiableAt hmem
  have hev : planarWirtingerDeriv u =ᶠ[𝓝 z] deriv u :=
    Filter.eventuallyEq_of_mem hmem fun w hw ↦
      planarWirtingerDeriv_of_differentiableAt (hu_hol.differentiableAt (hΩ.mem_nhds hw))
  have hder_hol : DifferentiableAt ℂ (deriv u) z := (hu_hol.deriv hΩ).differentiableAt hmem
  rw [isothermalTension_apply, hev.planarWirtingerDerivBar,
    planarWirtingerDerivBar_of_differentiableAt hder_hol,
    planarWirtingerDerivBar_of_differentiableAt huz, mul_zero, add_zero]

/-- Pointwise Hopf differential coefficient `Λ(z) = e^{F(u(z))} ∂_z u(z) conj(∂_{\bar z} u(z))`
built over `Complex.hopfDiffCoeff`. -/
noncomputable def isothermalHopfDiff (F : ℂ → ℝ) (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.hopfDiffCoeff (Real.exp (F (u z))) (planarWirtingerDeriv u z)
    (planarWirtingerDerivBar u z)

lemma isothermalHopfDiff_def (F : ℂ → ℝ) (u : ℂ → ℂ) :
    isothermalHopfDiff F u = fun z ↦
      Complex.hopfDiffCoeff (Real.exp (F (u z))) (planarWirtingerDeriv u z)
        (planarWirtingerDerivBar u z) := rfl

@[grind =] lemma isothermalHopfDiff_apply (F : ℂ → ℝ) (u : ℂ → ℂ) (z : ℂ) :
    isothermalHopfDiff F u z =
      Complex.hopfDiffCoeff (Real.exp (F (u z))) (planarWirtingerDeriv u z)
        (planarWirtingerDerivBar u z) := rfl

/-- Explicit expansion `isothermalHopfDiff F u z = e^{F(u z)} * ∂_z u(z) * conj(∂_{\bar z} u(z))`.
-/
theorem isothermalHopfDiff_eq_mul_conj (F : ℂ → ℝ) (u : ℂ → ℂ) (z : ℂ) :
    isothermalHopfDiff F u z =
      (Real.exp (F (u z)) : ℂ) * planarWirtingerDeriv u z * conj (planarWirtingerDerivBar u z) := by
  rw [isothermalHopfDiff_apply, hopfDiffCoeff_def]

/-- Expression of `isothermalHopfDiff` in the paper's notation `e^{F(u)} ∂_z u ∂_z \bar u`
at any real-differentiable point `z` of `u`. -/
theorem isothermalHopfDiff_eq_mul_planarWirtingerDeriv_conj (F : ℂ → ℝ) {u : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) :
    isothermalHopfDiff F u z =
      (Real.exp (F (u z)) : ℂ) * planarWirtingerDeriv u z *
        planarWirtingerDeriv (fun w ↦ conj (u w)) z := by
  rw [isothermalHopfDiff_eq_mul_conj, planarWirtingerDeriv_conj_comp hu]

/-- Beltrami correspondence predicate: a planar map `u : ℂ → ℂ` corresponds to a real function
`w : ℂ → ℝ` on `Ω` if `∂_z u(z) ≠ 0` and `μ_u(z) = ∂_{\bar z} u(z) / ∂_z u(z) = exp(-2 w(z))` for
every `z ∈ Ω`. -/
def CorrespondsToSinhGordonOn (Ω : Set ℂ) (w : ℂ → ℝ) (u : ℂ → ℂ) : Prop :=
  ∀ z ∈ Ω, planarWirtingerDeriv u z ≠ 0 ∧ Complex.beltramiCoeff u z = Real.exp (-2 * w z)

lemma correspondsToSinhGordonOn_def (Ω : Set ℂ) (w : ℂ → ℝ) (u : ℂ → ℂ) :
    CorrespondsToSinhGordonOn Ω w u ↔
      ∀ z ∈ Ω, planarWirtingerDeriv u z ≠ 0 ∧
        Complex.beltramiCoeff u z = Real.exp (-2 * w z) := Iff.rfl

@[simp, grind =] lemma correspondsToSinhGordonOn_iff {Ω : Set ℂ} {w : ℂ → ℝ} {u : ℂ → ℂ} :
    CorrespondsToSinhGordonOn Ω w u ↔
      ∀ z ∈ Ω, planarWirtingerDeriv u z ≠ 0 ∧
        Complex.beltramiCoeff u z = Real.exp (-2 * w z) := Iff.rfl

/-- Equivalent product-form characterization of `CorrespondsToSinhGordonOn`:
`∂_z u(z) ≠ 0` and `∂_{\bar z} u(z) = exp(-2 w(z)) * ∂_z u(z)` on `Ω`. -/
theorem correspondsToSinhGordonOn_iff_planarWirtingerDerivBar_eq {Ω : Set ℂ} {w : ℂ → ℝ}
    {u : ℂ → ℂ} :
    CorrespondsToSinhGordonOn Ω w u ↔
      ∀ z ∈ Ω, planarWirtingerDeriv u z ≠ 0 ∧
        planarWirtingerDerivBar u z = (Real.exp (-2 * w z) : ℂ) * planarWirtingerDeriv u z := by
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h z hz
    rw [beltramiCoeff_apply, div_eq_iff h1] at h2
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := h z hz
    exact ⟨h1, by rw [beltramiCoeff_apply, h2, mul_div_cancel_right₀ _ h1]⟩

/-- Restriction of `CorrespondsToSinhGordonOn` to a subset. -/
theorem CorrespondsToSinhGordonOn.mono {Ω' Ω : Set ℂ} {w : ℂ → ℝ} {u : ℂ → ℂ}
    (h : CorrespondsToSinhGordonOn Ω w u) (hsub : Ω' ⊆ Ω) :
    CorrespondsToSinhGordonOn Ω' w u :=
  fun z hz ↦ h z (hsub hz)

/-- First-order complex characteristic PDE `∂_x Φ + I * coth(w) * ∂_y Φ = 0` (with `sinh(w) ≠ 0`)
associated with the characteristics `dy / dx = I coth(w)`. -/
def SolvesCharacteristicPDEOn (Ω : Set ℂ) (w : ℂ → ℝ) (Φ : ℂ → ℂ) : Prop :=
  ∀ z ∈ Ω, Real.sinh (w z) ≠ 0 ∧
    partialX Φ z + I * (Real.cosh (w z) / Real.sinh (w z) : ℂ) * partialY Φ z = 0

lemma solvesCharacteristicPDEOn_def (Ω : Set ℂ) (w : ℂ → ℝ) (Φ : ℂ → ℂ) :
    SolvesCharacteristicPDEOn Ω w Φ ↔
      ∀ z ∈ Ω, Real.sinh (w z) ≠ 0 ∧
        partialX Φ z + I * (Real.cosh (w z) / Real.sinh (w z) : ℂ) * partialY Φ z = 0 := Iff.rfl

@[simp, grind =] lemma solvesCharacteristicPDEOn_iff {Ω : Set ℂ} {w : ℂ → ℝ} {Φ : ℂ → ℂ} :
    SolvesCharacteristicPDEOn Ω w Φ ↔
      ∀ z ∈ Ω, Real.sinh (w z) ≠ 0 ∧
        partialX Φ z + I * (Real.cosh (w z) / Real.sinh (w z) : ℂ) * partialY Φ z = 0 := Iff.rfl

/-- Restriction of `SolvesCharacteristicPDEOn` to a subset. -/
theorem SolvesCharacteristicPDEOn.mono {Ω' Ω : Set ℂ} {w : ℂ → ℝ} {Φ : ℂ → ℂ}
    (h : SolvesCharacteristicPDEOn Ω w Φ) (hsub : Ω' ⊆ Ω) :
    SolvesCharacteristicPDEOn Ω' w Φ :=
  fun z hz ↦ h z (hsub hz)

end IsothermalHarmonicMaps

/-! ### 2. Poincaré Upper Half-Plane Target Data and Sectional Curvature `-1` -/

section PoincareUpperHalfPlane

/-- Open upper half-plane `{w ∈ ℂ | 0 < w.im}` in `ℂ`. -/
def poincareUpperHalfPlaneSet : Set ℂ :=
  {w : ℂ | 0 < w.im}

lemma poincareUpperHalfPlaneSet_def : poincareUpperHalfPlaneSet = {w : ℂ | 0 < w.im} := rfl

@[simp, grind =] lemma mem_poincareUpperHalfPlaneSet_iff {w : ℂ} :
    w ∈ poincareUpperHalfPlaneSet ↔ 0 < w.im := Iff.rfl

/-- Openness of `poincareUpperHalfPlaneSet`. -/
theorem isOpen_poincareUpperHalfPlaneSet : IsOpen poincareUpperHalfPlaneSet :=
  isOpen_lt continuous_const continuous_im

lemma I_mem_poincareUpperHalfPlaneSet : I ∈ poincareUpperHalfPlaneSet := by simp

/-- Bundled open upper half-plane `{p ∈ ℝ² | 0 < p 1}` in `EuclideanSpace ℝ (Fin 2)`. -/
def poincareUpperHalfPlaneOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{p : EuclideanSpace ℝ (Fin 2) | 0 < p 1},
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous⟩

lemma poincareUpperHalfPlaneOpens_def :
    (poincareUpperHalfPlaneOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      {p : EuclideanSpace ℝ (Fin 2) | 0 < p 1} := rfl

@[simp, grind =] lemma mem_poincareUpperHalfPlaneOpens_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ poincareUpperHalfPlaneOpens ↔ 0 < p 1 := Iff.rfl

lemma complexToEuclid2_mem_poincareUpperHalfPlaneOpens_iff {w : ℂ} :
    complexToEuclid2 w ∈ poincareUpperHalfPlaneOpens ↔ w ∈ poincareUpperHalfPlaneSet := by simp

lemma complexToEuclid2_symm_mem_poincareUpperHalfPlaneSet_iff
    {p : EuclideanSpace ℝ (Fin 2)} :
    complexToEuclid2.symm p ∈ poincareUpperHalfPlaneSet ↔ p ∈ poincareUpperHalfPlaneOpens := by simp

/-- Isothermal conformal exponent `F(w) = -2 log(Im w)` of the Poincaré upper half-plane metric
`e^{F(w)} |dw|² = (Im w)⁻² |dw|²`. -/
noncomputable def poincareConformalExp (w : ℂ) : ℝ :=
  -2 * Real.log w.im

lemma poincareConformalExp_def : poincareConformalExp = fun w : ℂ ↦ -2 * Real.log w.im := rfl

@[grind =] lemma poincareConformalExp_apply (w : ℂ) :
    poincareConformalExp w = -2 * Real.log w.im := rfl

/-- Smoothness (`C^n` for any `n`) of `poincareConformalExp` on `poincareUpperHalfPlaneSet`. -/
theorem contDiffOn_poincareConformalExp {n : WithTop ℕ∞} :
    ContDiffOn ℝ n poincareConformalExp poincareUpperHalfPlaneSet := by
  intro w hw
  have hne : w.im ≠ 0 := (mem_poincareUpperHalfPlaneSet_iff.mp hw).ne'
  exact (contDiffAt_const.mul ((Real.contDiffAt_log.mpr hne).comp w
    imCLM.contDiff.contDiffAt)).contDiffWithinAt

/-- Exponential of `poincareConformalExp`: for `0 < w.im`, `exp(-2 log(Im w)) = (Im w)⁻²`. -/
theorem exp_poincareConformalExp {w : ℂ} (hw : 0 < w.im) :
    Real.exp (poincareConformalExp w) = (w.im ^ 2)⁻¹ := by
  have hlp : 2 * Real.log w.im = Real.log (w.im ^ 2) := by rw [Real.log_pow]; norm_num
  rw [poincareConformalExp_apply, show (-2 : ℝ) * Real.log w.im = -(2 * Real.log w.im) by ring,
    Real.exp_neg, hlp, Real.exp_log (pow_pos hw 2)]

/-- Holomorphic Wirtinger derivative of `poincareConformalExp` on `{w ∈ ℂ | 0 < w.im}`:
`∂_w (-2 log(Im w)) = I / Im w`. -/
theorem planarWirtingerDeriv_poincareConformalExp {w : ℂ} (hw : 0 < w.im) :
    planarWirtingerDeriv (fun ζ ↦ (poincareConformalExp ζ : ℂ)) w = I / (w.im : ℂ) := by
  have hcd : ContDiffAt ℝ 1 poincareConformalExp w :=
    contDiffOn_poincareConformalExp.contDiffAt (isOpen_poincareUpperHalfPlaneSet.mem_nhds hw)
  have hd : DifferentiableAt ℝ poincareConformalExp w := hcd.differentiableAt one_ne_zero
  have hx : partialX poincareConformalExp w = 0 :=
    partialX_comp_im (fun y : ℝ ↦ -2 * Real.log y) w
  have hy : partialY poincareConformalExp w = -2 * (w.im)⁻¹ := by
    rw [show poincareConformalExp = fun ζ : ℂ ↦ (-2 : ℝ) * Real.log ζ.im from rfl,
      partialY_comp_im (fun y : ℝ ↦ (-2 : ℝ) * Real.log y) w,
      ((Real.hasDerivAt_log hw.ne').const_mul (-2 : ℝ)).deriv]
  rw [planarWirtingerDeriv_ofReal_comp hd, hx, hy]
  have him_ne : (w.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  push_cast
  field_simp [him_ne]
  ring

/-- Explicit Poincaré upper-half-plane tension formula when `0 < (u z).im`. -/
theorem isothermalTension_poincareConformalExp (u : ℂ → ℂ) {z : ℂ} (hu : 0 < (u z).im) :
    isothermalTension poincareConformalExp u z =
      planarWirtingerDerivBar (planarWirtingerDeriv u) z +
        (I / ((u z).im : ℂ)) * planarWirtingerDeriv u z * planarWirtingerDerivBar u z := by
  rw [isothermalTension_apply, planarWirtingerDeriv_poincareConformalExp hu]

/-- Real-component equivalence for harmonicity into the Poincaré upper half-plane (`0 < (u z).im`).
-/
theorem isothermalTension_poincareConformalExp_eq_zero_iff {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (him : 0 < (u z).im) :
    isothermalTension poincareConformalExp u z = 0 ↔
      let R : ℂ → ℝ := fun w ↦ (u w).re
      let S : ℂ → ℝ := fun w ↦ (u w).im
      Δ R z - 2 / S z * (partialX R z * partialX S z + partialY R z * partialY S z) = 0 ∧
      Δ S z + 1 / S z *
        (partialX R z ^ 2 + partialY R z ^ 2 - partialX S z ^ 2 - partialY S z ^ 2) = 0 := by
  dsimp only
  set R : ℂ → ℝ := fun w ↦ (u w).re
  set S : ℂ → ℝ := fun w ↦ (u w).im
  have hFcd : ContDiffAt ℝ 1 poincareConformalExp (u z) :=
    contDiffOn_poincareConformalExp.contDiffAt (isOpen_poincareUpperHalfPlaneSet.mem_nhds him)
  have hFd : DifferentiableAt ℝ poincareConformalExp (u z) := hFcd.differentiableAt one_ne_zero
  have hx : partialX poincareConformalExp (u z) = 0 :=
    partialX_comp_im (fun y : ℝ ↦ -2 * Real.log y) (u z)
  have hy : partialY poincareConformalExp (u z) = -2 * (S z)⁻¹ := by
    rw [show poincareConformalExp = fun ζ : ℂ ↦ (-2 : ℝ) * Real.log ζ.im from rfl,
      partialY_comp_im (fun y : ℝ ↦ (-2 : ℝ) * Real.log y) (u z),
      ((Real.hasDerivAt_log him.ne').const_mul (-2 : ℝ)).deriv]
  rw [isothermalTension_eq_zero_iff_real hu hFd]
  dsimp only [R, S] at hx hy ⊢
  rw [hx, hy]
  have hne : (u z).im ≠ 0 := him.ne'
  constructor <;> intro ⟨h1, h2⟩ <;> constructor
  · convert h1 using 1; field_simp [hne]; ring
  · convert h2 using 1; field_simp [hne]; ring
  · convert h1 using 1; field_simp [hne]; ring
  · convert h2 using 1; field_simp [hne]; ring

/-- Smoothness of the Euclidean Poincaré conformal factor `p ↦ (p 1 ^ 2)⁻¹` on
`poincareUpperHalfPlaneOpens`. -/
theorem contDiffOn_poincareUpperHalfPlane_factor :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 1 ^ 2)⁻¹)
      poincareUpperHalfPlaneOpens := by
  intro p hp
  have hne : p 1 ^ 2 ≠ 0 := pow_ne_zero 2 (mem_poincareUpperHalfPlaneOpens_iff.mp hp).ne'
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.pow 2).inv
    hne).contDiffWithinAt

/-- Strict positivity of the Euclidean Poincaré conformal factor `p ↦ (p 1 ^ 2)⁻¹` on
`poincareUpperHalfPlaneOpens`. -/
theorem poincareUpperHalfPlane_factor_pos {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ poincareUpperHalfPlaneOpens) : 0 < (p 1 ^ 2)⁻¹ :=
  inv_pos.mpr (pow_pos (mem_poincareUpperHalfPlaneOpens_iff.mp hp) 2)

/-- Canonical `TauCeti` Riemannian metric `(p 1)⁻² (dp₀² + dp₁²)` on the Poincaré upper half-plane
`poincareUpperHalfPlaneOpens`. -/
noncomputable def poincareUpperHalfPlaneMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun p : poincareUpperHalfPlaneOpens ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :=
  TauCeti.Manifold.isothermalMetric poincareUpperHalfPlaneOpens (fun p ↦ (p 1 ^ 2)⁻¹)
    contDiffOn_poincareUpperHalfPlane_factor (fun _ hp ↦ poincareUpperHalfPlane_factor_pos hp)

lemma poincareUpperHalfPlaneMetric_def :
    poincareUpperHalfPlaneMetric =
      TauCeti.Manifold.isothermalMetric poincareUpperHalfPlaneOpens (fun p ↦ (p 1 ^ 2)⁻¹)
        contDiffOn_poincareUpperHalfPlane_factor
        (fun _ hp ↦ poincareUpperHalfPlane_factor_pos hp) := rfl

/-- The Poincaré upper half-plane isothermal metric `(p 1)⁻² (dp₀² + dp₁²)` on
`poincareUpperHalfPlaneOpens` has constant Levi-Civita sectional curvature `-1` on every linearly
independent pair of tangent vectors. -/
theorem sectionalCurvature_isothermalMetric_poincareUpperHalfPlane
    (p : poincareUpperHalfPlaneOpens)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p)
    (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : RiemannianBundle
        (fun q : poincareUpperHalfPlaneOpens ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :=
        ⟨(TauCeti.Manifold.isothermalMetric poincareUpperHalfPlaneOpens (fun q ↦ (q 1 ^ 2)⁻¹)
          contDiffOn_poincareUpperHalfPlane_factor
          (fun _ hq ↦ poincareUpperHalfPlane_factor_pos hq)).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        poincareUpperHalfPlaneOpens).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p u v) = -1 := by
  rw [TauCeti.Manifold.sectionalCurvature_isothermalMetric poincareUpperHalfPlaneOpens
    (fun q ↦ (q 1 ^ 2)⁻¹) contDiffOn_poincareUpperHalfPlane_factor
    (fun _ hq ↦ poincareUpperHalfPlane_factor_pos hq) p u v huv]
  have hp1 : 0 < p.1 1 := mem_poincareUpperHalfPlaneOpens_iff.mp p.2
  have hlog_eq :
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.log ((q 1 ^ 2)⁻¹)) =ᶠ[𝓝 p.1]
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ) * Real.log (q 1)) := by
    filter_upwards [poincareUpperHalfPlaneOpens.isOpen.mem_nhds p.2] with q _
    rw [Real.log_inv, Real.log_pow]; push_cast; ring
  have hlap :
      TauCeti.Manifold.euclidLaplacian2D (fun q ↦ Real.log ((q 1 ^ 2)⁻¹)) p.1 =
        2 * (p.1 1 ^ 2)⁻¹ := by
    rw [TauCeti.Manifold.euclidLaplacian2D_eq_laplacian,
      (InnerProductSpace.laplacian_congr_nhds hlog_eq).eq_of_nhds,
      ← TauCeti.Manifold.euclidLaplacian2D_eq_laplacian,
      TauCeti.Manifold.euclidLaplacian2D_coord1
        (contDiffAt_const.mul (Real.contDiffAt_log.mpr hp1.ne'))]
    have hd1 : deriv (fun t : ℝ ↦ (-2 : ℝ) * Real.log t) =ᶠ[𝓝 (p.1 1)]
        (fun t : ℝ ↦ (-2 : ℝ) * t⁻¹) := by
      filter_upwards [Ioi_mem_nhds hp1] with t ht
      exact ((Real.hasDerivAt_log (Set.mem_Ioi.mp ht).ne').const_mul (-2)).deriv
    rw [hd1.deriv_eq, ((hasDerivAt_inv hp1.ne').const_mul (-2 : ℝ)).deriv]; ring
  rw [hlap]
  have hne : p.1 1 ≠ 0 := hp1.ne'
  field_simp [hne]

/-- Bundled-metric version of `sectionalCurvature_isothermalMetric_poincareUpperHalfPlane` for
`poincareUpperHalfPlaneMetric`. -/
theorem sectionalCurvature_poincareUpperHalfPlane
    (p : poincareUpperHalfPlaneOpens)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p)
    (huv : LinearIndependent ℝ ![u, v]) :
    (let _ : RiemannianBundle
        (fun q : poincareUpperHalfPlaneOpens ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :=
        ⟨poincareUpperHalfPlaneMetric.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        poincareUpperHalfPlaneOpens).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p u v) = -1 := by
  rw [poincareUpperHalfPlaneMetric_def]
  exact sectionalCurvature_isothermalMetric_poincareUpperHalfPlane p u v huv

end PoincareUpperHalfPlane

/-! ### 3. Hopf Differential Holomorphicity & Pullback Metric Curvature (Section 2, Prop. 1) -/

section HopfDifferentialCriterion

private lemma planarWirtingerDerivBar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    planarWirtingerDerivBar (fun w ↦ f w * g w) z =
      planarWirtingerDerivBar f z * g z + f z * planarWirtingerDerivBar g z := by
  rw [planarWirtingerDerivBar_eq_partial, planarWirtingerDerivBar_eq_partial,
    planarWirtingerDerivBar_eq_partial, partialX_mul hf hg, partialY_mul hf hg]
  ring

/-- **Fundamental Hopf–tension Wirtinger identity** (Section 2, Proposition 1): for any `C²` map
`u : ℂ → ℂ` and `C²` conformal exponent `F : ℂ → ℝ` at
`u z`, `∂_{\bar z} (e^{F(u)} ∂_z u conj(∂_{\bar z} u))(z) =
  e^{F(u z)} * (conj(∂_{\bar z} u z) * τ(u)(z) + ∂_z u z * conj(τ(u)(z)))`
where `τ(u) = isothermalTension F u`. -/
theorem planarWirtingerDerivBar_isothermalHopfDiff {F : ℂ → ℝ} {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (hF : ContDiffAt ℝ 2 F (u z)) :
    planarWirtingerDerivBar (isothermalHopfDiff F u) z =
      (Real.exp (F (u z)) : ℂ) *
        (conj (planarWirtingerDerivBar u z) * isothermalTension F u z +
          planarWirtingerDeriv u z * conj (isothermalTension F u z)) := by
  have hud : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  have hFd : DifferentiableAt ℝ F (u z) := hF.differentiableAt (by simp)
  have huz_cd : ContDiffAt ℝ 1 (planarWirtingerDeriv u) z := by
    have hfun : planarWirtingerDeriv u = fun w ↦ (2 : ℂ)⁻¹ * (partialX u w - I * partialY u w) :=
      funext (planarWirtingerDeriv_eq_partial u)
    rw [hfun]
    exact contDiffAt_const.mul ((contDiffAt_partialX hu (m := 1) (by norm_num)).sub
      (contDiffAt_const.mul (contDiffAt_partialY hu (m := 1) (by norm_num))))
  have hubar_cd : ContDiffAt ℝ 1 (planarWirtingerDerivBar u) z := by
    have hfun : planarWirtingerDerivBar u =
        fun w ↦ (2 : ℂ)⁻¹ * (partialX u w + I * partialY u w) :=
      funext (planarWirtingerDerivBar_eq_partial u)
    rw [hfun]
    exact contDiffAt_const.mul ((contDiffAt_partialX hu (m := 1) (by norm_num)).add
      (contDiffAt_const.mul (contDiffAt_partialY hu (m := 1) (by norm_num))))
  have huz_d : DifferentiableAt ℝ (planarWirtingerDeriv u) z := huz_cd.differentiableAt one_ne_zero
  have hubar_d : DifferentiableAt ℝ (planarWirtingerDerivBar u) z :=
    hubar_cd.differentiableAt one_ne_zero
  have hconj_hubar_d : DifferentiableAt ℝ (fun w ↦ conj (planarWirtingerDerivBar u w)) z :=
    differentiable_conj.differentiableAt.comp z hubar_d
  have hFu_d : DifferentiableAt ℝ (fun w ↦ F (u w)) z := hFd.comp z hud
  have hexp_d : DifferentiableAt ℝ (fun w ↦ (Real.exp (F (u w)) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (Real.differentiable_exp.differentiableAt.comp z hFu_d)
  have hfun : isothermalHopfDiff F u = fun w ↦
      ((Real.exp (F (u w)) : ℂ) * planarWirtingerDeriv u w) *
        conj (planarWirtingerDerivBar u w) :=
    funext fun w ↦ isothermalHopfDiff_eq_mul_conj F u w
  rw [hfun,
    planarWirtingerDerivBar_mul
      (f := fun w ↦ (Real.exp (F (u w)) : ℂ) * planarWirtingerDeriv u w)
      (hexp_d.mul huz_d) hconj_hubar_d,
    planarWirtingerDerivBar_mul (f := fun w ↦ (Real.exp (F (u w)) : ℂ)) hexp_d huz_d]
  have hexp_bar : planarWirtingerDerivBar (fun w ↦ (Real.exp (F (u w)) : ℂ)) z =
      (Real.exp (F (u z)) : ℂ) * planarWirtingerDerivBar (fun w ↦ (F (u w) : ℂ)) z := by
    have hexp_dR : DifferentiableAt ℝ (fun w ↦ Real.exp (F (u w))) z :=
      Real.differentiable_exp.differentiableAt.comp z hFu_d
    rw [planarWirtingerDerivBar_ofReal_comp hexp_dR,
      planarWirtingerDerivBar_ofReal_comp hFu_d,
      partialX_comp_real_scalar Real.differentiable_exp.differentiableAt hFu_d,
      partialY_comp_real_scalar Real.differentiable_exp.differentiableAt hFu_d,
      Real.deriv_exp]
    push_cast; ring
  have hFu_bar : planarWirtingerDerivBar (fun w ↦ (F (u w) : ℂ)) z =
      planarWirtingerDeriv (fun w ↦ (F w : ℂ)) (u z) * planarWirtingerDerivBar u z +
        conj (planarWirtingerDeriv (fun w ↦ (F w : ℂ)) (u z)) *
          conj (planarWirtingerDeriv u z) := by
    have hcomp := planarWirtingerDerivBar_comp (g := fun w ↦ (F w : ℂ)) (F := u)
      (ofRealCLM.differentiableAt.comp (u z) hFd) hud
    change planarWirtingerDerivBar ((fun w ↦ (F w : ℂ)) ∘ u) z = _
    rw [hcomp, planarWirtingerDerivBar_ofReal_eq_conj]
  have hconj_bar : planarWirtingerDerivBar (fun w ↦ conj (planarWirtingerDerivBar u w)) z =
      conj (planarWirtingerDeriv (planarWirtingerDerivBar u) z) :=
    planarWirtingerDerivBar_conj_comp hubar_d
  have hcomm : planarWirtingerDeriv (planarWirtingerDerivBar u) z =
      planarWirtingerDerivBar (planarWirtingerDeriv u) z := by
    rw [planarWirtingerDeriv_planarWirtingerDerivBar hu,
      planarWirtingerDerivBar_planarWirtingerDeriv hu]
  rw [hexp_bar, hFu_bar, hconj_bar, hcomm, isothermalTension_apply, map_add, map_mul, map_mul]
  ring

/-- **Proposition 1 (`\label{prop:Hopf}`, necessity)**: if `u : Ω → V` is an isothermal harmonic
map into `(V, e^F |dw|²)` with `F` of class `C²`, then `∂_{\bar z} Λ = 0` throughout `Ω`. -/
theorem IsIsothermalHarmonicMapOn.planarWirtingerDerivBar_isothermalHopfDiff_eq_zero
    {Ω V : Set ℂ} {F : ℂ → ℝ} {u : ℂ → ℂ} (hu : IsIsothermalHarmonicMapOn Ω V F u)
    (hF2 : ContDiffOn ℝ 2 F V) {z : ℂ} (hz : z ∈ Ω) :
    planarWirtingerDerivBar (isothermalHopfDiff F u) z = 0 := by
  have hu2 : ContDiffAt ℝ 2 u z := hu.2.2.2.1.contDiffAt (hu.1.mem_nhds hz)
  have hFz : ContDiffAt ℝ 2 F (u z) := hF2.contDiffAt (hu.2.1.mem_nhds (hu.2.2.1 hz))
  rw [planarWirtingerDerivBar_isothermalHopfDiff hu2 hFz, hu.2.2.2.2.2 z hz,
    map_zero, mul_zero, mul_zero, add_zero, mul_zero]

/-- **Proposition 1 (`\label{prop:Hopf}`, sufficiency)**: if `∂_{\bar z} Λ = 0` on `Ω` and `u`
is non-degenerate (`‖∂_z u(z)‖² ≠ ‖∂_{\bar z} u(z)‖²`, i.e. nonvanishing Jacobian), then `u` is
an isothermal harmonic map into `(V, e^F |dw|²)`. -/
theorem isIsothermalHarmonicMapOn_of_planarWirtingerDerivBar_isothermalHopfDiff_eq_zero
    {Ω V : Set ℂ} {F : ℂ → ℝ} {u : ℂ → ℂ} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hmaps : Set.MapsTo u Ω V) (hu2 : ContDiffOn ℝ 2 u Ω) (hF2 : ContDiffOn ℝ 2 F V)
    (hhol : ∀ z ∈ Ω, planarWirtingerDerivBar (isothermalHopfDiff F u) z = 0)
    (hnondeg : ∀ z ∈ Ω, ‖planarWirtingerDeriv u z‖ ^ 2 ≠ ‖planarWirtingerDerivBar u z‖ ^ 2) :
    IsIsothermalHarmonicMapOn Ω V F u := by
  refine ⟨hΩ, hV, hmaps, hu2, hF2.of_le (by simp), fun z hz ↦ ?_⟩
  have huz : ContDiffAt ℝ 2 u z := hu2.contDiffAt (hΩ.mem_nhds hz)
  have hFz : ContDiffAt ℝ 2 F (u z) := hF2.contDiffAt (hV.mem_nhds (hmaps hz))
  have h0 := hhol z hz
  rw [planarWirtingerDerivBar_isothermalHopfDiff huz hFz] at h0
  have hexp_ne : ((Real.exp (F (u z)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hlin : conj (planarWirtingerDerivBar u z) * isothermalTension F u z +
      planarWirtingerDeriv u z * conj (isothermalTension F u z) = 0 :=
    (mul_eq_zero.mp h0).resolve_left hexp_ne
  set a := planarWirtingerDeriv u z
  set b := planarWirtingerDerivBar u z
  set τ := isothermalTension F u z
  have hconj_lin : b * conj τ + conj a * τ = 0 := by
    have hc := congrArg conj hlin
    simpa [a, b, τ] using hc
  have hdet_τ : ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * τ = 0 := by
    have h1 : ((‖a‖ ^ 2 : ℝ) : ℂ) = conj a * a := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
    have h2 : ((‖b‖ ^ 2 : ℝ) : ℂ) = conj b * b := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
    rw [ofReal_sub, h1, h2]
    linear_combination a * hconj_lin - b * hlin
  have hdet_ne : ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (sub_ne_zero.mpr (hnondeg z hz))
  exact (mul_eq_zero.mp hdet_τ).resolve_left hdet_ne

/-- **Normalized Hopf coordinate criterion (Eq. `\label{Hopfnew}`)**: if `u : Ω → V` corresponds
to `w` (`CorrespondsToSinhGordonOn Ω w u`) with `w(z) ≠ 0` and has constant Hopf differential
`isothermalHopfDiff F u z = 1` on `Ω` (Eq. `\label{Hopfnew}`), then `u` is a harmonic map into
`(V, e^F |dw|²)`. -/
theorem isIsothermalHarmonicMapOn_of_normalizedHopf_corresponds
    {Ω V : Set ℂ} {F : ℂ → ℝ} {w : ℂ → ℝ} {u : ℂ → ℂ} (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hmaps : Set.MapsTo u Ω V) (hu2 : ContDiffOn ℝ 2 u Ω) (hF2 : ContDiffOn ℝ 2 F V)
    (hcorr : CorrespondsToSinhGordonOn Ω w u) (hw_ne : ∀ z ∈ Ω, w z ≠ 0)
    (hhopf : ∀ z ∈ Ω, isothermalHopfDiff F u z = 1) :
    IsIsothermalHarmonicMapOn Ω V F u := by
  refine isIsothermalHarmonicMapOn_of_planarWirtingerDerivBar_isothermalHopfDiff_eq_zero
    hΩ hV hmaps hu2 hF2 (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hev : isothermalHopfDiff F u =ᶠ[𝓝 z] fun _ : ℂ ↦ (1 : ℂ) :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) fun ζ hζ ↦ hhopf ζ hζ
    rw [hev.planarWirtingerDerivBar, planarWirtingerDerivBar_const]
  · obtain ⟨huz_ne, hbel⟩ := correspondsToSinhGordonOn_iff_planarWirtingerDerivBar_eq.mp hcorr z hz
    rw [hbel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow]
    intro heq
    have hnorm_pos : 0 < ‖planarWirtingerDeriv u z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr huz_ne)
    have hexp_sq : Real.exp (-2 * w z) ^ 2 = 1 := by nlinarith
    have hexp_eq : Real.exp (-2 * w z) = 1 := by
      nlinarith [Real.exp_pos (-2 * w z)]
    have hw0 : -2 * w z = 0 := Real.exp_injective (hexp_eq.trans Real.exp_zero.symm)
    exact hw_ne z hz (by linarith)

/-- Brioschi Gaussian curvature formula for an orthogonal metric `E(x,y) dx² + G(x,y) dy²` on
`ℂ`: `K = -(2 √(EG))⁻¹ (∂_x (∂_x G / √(EG)) + ∂_y (∂_y E / √(EG)))`. -/
noncomputable def orthogonalCurvature2D (E G : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(2 * Real.sqrt (E z * G z))⁻¹ *
    (partialX (fun ζ ↦ partialX G ζ / Real.sqrt (E ζ * G ζ)) z +
      partialY (fun ζ ↦ partialY E ζ / Real.sqrt (E ζ * G ζ)) z)

lemma orthogonalCurvature2D_def (E G : ℂ → ℝ) :
    orthogonalCurvature2D E G = fun z ↦
      -(2 * Real.sqrt (E z * G z))⁻¹ *
        (partialX (fun ζ ↦ partialX G ζ / Real.sqrt (E ζ * G ζ)) z +
          partialY (fun ζ ↦ partialY E ζ / Real.sqrt (E ζ * G ζ)) z) := rfl

lemma orthogonalCurvature2D_apply (E G : ℂ → ℝ) (z : ℂ) :
    orthogonalCurvature2D E G z =
      -(2 * Real.sqrt (E z * G z))⁻¹ *
        (partialX (fun ζ ↦ partialX G ζ / Real.sqrt (E ζ * G ζ)) z +
          partialY (fun ζ ↦ partialY E ζ / Real.sqrt (E ζ * G ζ)) z) := rfl

/-- **Pullback metric curvature `-1` for sinh-Gordon solutions** (Section 2, Eqs. `\label{Hopfnew}`
and Eq. 5): when `Δ w(z) = 2 sinh(2 w(z))` and `sinh(w(z)) ≠ 0`, the pullback metric
`4 cosh²(w) dx² + 4 sinh²(w) dy²` has Gaussian curvature `-1`. -/
theorem sinhGordonPullbackCurvature_eq_neg_one {w : ℂ → ℝ} {z : ℂ}
    (hw2 : ContDiffAt ℝ 2 w z) (hw_eq : Δ w z = 2 * Real.sinh (2 * w z))
    (hsh_ne : Real.sinh (w z) ≠ 0) :
    orthogonalCurvature2D (fun ζ ↦ 4 * Real.cosh (w ζ) ^ 2)
      (fun ζ ↦ 4 * Real.sinh (w ζ) ^ 2) z = -1 := by
  have hwd : DifferentiableAt ℝ w z := hw2.differentiableAt (by simp)
  have hwx : DifferentiableAt ℝ (partialX w) z :=
    (contDiffAt_partialX hw2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hwy : DifferentiableAt ℝ (partialY w) z :=
    (contDiffAt_partialY hw2 (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hnhds : ∀ᶠ ζ in 𝓝 z, DifferentiableAt ℝ w ζ ∧ Real.sinh (w ζ) ≠ 0 := by
    have h1 : ∀ᶠ ζ in 𝓝 z, DifferentiableAt ℝ w ζ :=
      (hw2.eventually (by simp)).mono fun ζ hζ ↦ hζ.differentiableAt (by simp)
    have h2 : ∀ᶠ ζ in 𝓝 z, Real.sinh (w ζ) ≠ 0 :=
      (Real.continuous_sinh.continuousAt.comp hwd.continuousAt).eventually_ne hsh_ne
    exact h1.and h2
  have hsqrt_fn : ∀ ζ, Real.sqrt ((4 * Real.cosh (w ζ) ^ 2) * (4 * Real.sinh (w ζ) ^ 2)) =
      4 * Real.cosh (w ζ) * |Real.sinh (w ζ)| := fun ζ ↦ by
    have hprod : (4 * Real.cosh (w ζ) ^ 2) * (4 * Real.sinh (w ζ) ^ 2) =
        (4 * Real.cosh (w ζ) * Real.sinh (w ζ)) ^ 2 := by ring
    rw [hprod, Real.sqrt_sq_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (Real.cosh_pos _)]
  have hsign : ∀ᶠ ζ in 𝓝 z, (0 < Real.sinh (w ζ) ↔ 0 < Real.sinh (w z)) := by
    by_cases hpos : 0 < Real.sinh (w z)
    · filter_upwards [continuousAt_const.eventually_lt
        (Real.continuous_sinh.continuousAt.comp hwd.continuousAt) hpos] with ζ hζ
      exact iff_of_true hζ hpos
    · have hneg : Real.sinh (w z) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hsh_ne
      filter_upwards [(Real.continuous_sinh.continuousAt.comp hwd.continuousAt).eventually_lt
        continuousAt_const hneg] with ζ hζ
      exact iff_of_false (not_lt.mpr hζ.le) hpos
  have hev_G : (fun ζ ↦ partialX (fun η ↦ 4 * Real.sinh (w η) ^ 2) ζ /
      Real.sqrt ((4 * Real.cosh (w ζ) ^ 2) * (4 * Real.sinh (w ζ) ^ 2))) =ᶠ[𝓝 z]
      fun ζ ↦ (if 0 < Real.sinh (w z) then (2 : ℝ) else -2) * partialX w ζ := by
    filter_upwards [hnhds, hsign] with ζ ⟨hζd, hζne⟩ hζs
    have hder : partialX (fun η ↦ 4 * Real.sinh (w η) ^ 2) ζ =
        8 * Real.sinh (w ζ) * Real.cosh (w ζ) * partialX w ζ := by
      have hg : HasDerivAt (fun t : ℝ ↦ 4 * Real.sinh t ^ 2)
          (4 * (2 * Real.sinh (w ζ) ^ 1 * Real.cosh (w ζ))) (w ζ) :=
        ((Real.hasDerivAt_sinh (w ζ)).pow 2).const_mul 4
      rw [partialX_comp_real_scalar hg.differentiableAt hζd, hg.deriv]; ring
    rw [hder, hsqrt_fn]
    have hch_ne : Real.cosh (w ζ) ≠ 0 := (Real.cosh_pos _).ne'
    split_ifs with hpos
    · have hp : 0 < Real.sinh (w ζ) := hζs.mpr hpos
      rw [abs_of_pos hp]; field_simp [hp.ne', hch_ne]; ring
    · have hn : Real.sinh (w ζ) < 0 := lt_of_le_of_ne (not_lt.mp (mt hζs.mp hpos)) hζne
      rw [abs_of_neg hn]; field_simp [hn.ne', hch_ne]; ring
  have hev_E : (fun ζ ↦ partialY (fun η ↦ 4 * Real.cosh (w η) ^ 2) ζ /
      Real.sqrt ((4 * Real.cosh (w ζ) ^ 2) * (4 * Real.sinh (w ζ) ^ 2))) =ᶠ[𝓝 z]
      fun ζ ↦ (if 0 < Real.sinh (w z) then (2 : ℝ) else -2) * partialY w ζ := by
    filter_upwards [hnhds, hsign] with ζ ⟨hζd, hζne⟩ hζs
    have hder : partialY (fun η ↦ 4 * Real.cosh (w η) ^ 2) ζ =
        8 * Real.cosh (w ζ) * Real.sinh (w ζ) * partialY w ζ := by
      have hg : HasDerivAt (fun t : ℝ ↦ 4 * Real.cosh t ^ 2)
          (4 * (2 * Real.cosh (w ζ) ^ 1 * Real.sinh (w ζ))) (w ζ) :=
        ((Real.hasDerivAt_cosh (w ζ)).pow 2).const_mul 4
      rw [partialY_comp_real_scalar hg.differentiableAt hζd, hg.deriv]; ring
    rw [hder, hsqrt_fn]
    have hch_ne : Real.cosh (w ζ) ≠ 0 := (Real.cosh_pos _).ne'
    split_ifs with hpos
    · have hp : 0 < Real.sinh (w ζ) := hζs.mpr hpos
      rw [abs_of_pos hp]; field_simp [hp.ne', hch_ne]; ring
    · have hn : Real.sinh (w ζ) < 0 := lt_of_le_of_ne (not_lt.mp (mt hζs.mp hpos)) hζne
      rw [abs_of_neg hn]; field_simp [hn.ne', hch_ne]; ring
  rw [orthogonalCurvature2D_apply, eventuallyEq_partialX hev_G, eventuallyEq_partialY hev_E,
    partialX_const_mul _ hwx, partialY_const_mul _ hwy, hsqrt_fn,
    ← mul_add, ← laplacian_eq_partialX_add_partialY hw2, hw_eq, Real.sinh_two_mul]
  have hch_ne : Real.cosh (w z) ≠ 0 := (Real.cosh_pos _).ne'
  split_ifs with hpos
  · rw [abs_of_pos hpos]; field_simp [hpos.ne', hch_ne]; ring
  · have hn : Real.sinh (w z) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hsh_ne
    rw [abs_of_neg hn]; field_simp [hn.ne', hch_ne]; ring

end HopfDifferentialCriterion

end Papers.arxiv_2212_09546
